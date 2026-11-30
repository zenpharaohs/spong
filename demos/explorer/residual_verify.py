"""Run exact connection checks in the inspector's background workers."""
from __future__ import annotations

from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from threading import Lock
from time import perf_counter

from scripts.isabelle_replay import (
    MARKER, REPO, IsabelleSession, ProofRejected, _afp_directory,
    _point, _poly, _rat, isabelle_executable,
)
from scripts.residual_scales import isabelle_int, residual_scales
from spong import close_trace, launch, merge_tree, mixed_trace, residual_trace, sturm

_CAPTURE_SECONDS = 2.
_MIXED_RESERVE = .5
_CAPTURE_TREE_CACHE_SIZE = 8

def _inventory(rows) -> str:
    cells = []
    for kind, b, *flag in rows:
        if kind == "gap" and not flag:
            cells.append(f"Gap {_rat(b)}")
        elif kind == "root" and len(flag) == 1 and isinstance(flag[0], bool):
            cells.append(f"Root {_rat(b)} {str(flag[0])}")
        else:
            raise ValueError("invalid residual inventory cell")
    return "[" + ", ".join(cells) + "]"


def theory_text(packet: dict, name: str = "Inspector_Replay") -> str:
    """The packet supplies exact numerals and constructors, never proof text."""
    first = packet["cell"]
    sign = first["sign"]
    if first["axis"] != "b" or sign not in (-1, 1):
        raise ValueError("the residual replay expects an oriented b-chart entrance")
    gcell = " ".join(("GCell True", _rat(sign), _rat(sign * Fraction(first["x"])),
                      _rat(sign * Fraction(first["h"])),
                      _poly(first["hi"]), _poly(first["lo"])))
    frames = ["RSlice " + " ".join(map(_rat, row)) for row in packet["frames"]]
    left, right = packet["rung"]
    al, ah, bl, bh = packet["box"]
    target_lo, target_hi = packet["target"]
    scales = packet.get("scales")
    if scales is None:
        scales = residual_scales(packet)
    if len(scales) != 9 or any(type(d) is not int or d <= 0 for d in scales):
        raise ValueError("expected nine positive integer scales")
    fields = {
        "rc_A": _poly(packet["A"]),
        "rc_B": _poly(packet["B"]),
        "rc_C": _rat(packet["C"]),
        "rc_left": _point(left),
        "rc_right": _point(right),
        "rc_first": gcell,
        "rc_b0": _rat(packet["entrance"][0][1]),
        "rc_b1": _rat(packet["exit_b"]),
        "rc_p": _poly(packet["p"]),
        "rc_entry": _rat(packet["error"]),
        "rc_exit": _rat(packet["exit_error"]),
        "rc_slices": "[\n    " + ",\n    ".join(frames) + "]",
        "rc_scales": "RScales " + " ".join(map(isabelle_int, scales)),
        "rc_inventory_lo": _rat(packet["inventory_lo"]),
        "rc_inventory": _inventory(packet["inventory"]),
        "rc_min_lo": _rat(target_lo),
        "rc_min_hi": _rat(target_hi),
        "rc_al": _rat(al),
        "rc_ah": _rat(ah),
        "rc_bl": _rat(bl),
        "rc_bh": _rat(bh),
        "rc_level": _rat(packet["level"]),
    }
    record = ",\n   ".join(f"{k} = {v}" for k, v in fields.items())
    return rf'''theory {name}
  imports Spong_Residual_Replay.Residual_Connection "HOL-Library.Code_Target_Numeral"
begin
definition packet :: residual_connection where
  "packet = \<lparr>
   {record}
  \<rparr>"

lemma packet_checked: "residual_connection_ok packet"
  by eval

interpretation accepted: checked_residual_connection packet
proof -
  have "rc_b0 packet \<noteq> rc_b1 packet"
    using packet_checked by (simp add: residual_connection_ok_def)
  then show "checked_residual_connection packet"
    by unfold_locales (use packet_checked in auto)
qed

lemmas rung_to_capture = accepted.checked_rung_flow
lemmas capture_is_minimum = accepted.destination_positive_hessian

ML \<open>
  val results = @{{thms rung_to_capture capture_is_minimum}};
  val _ = Thm.consolidate results;
  val _ = writeln "{MARKER}";
\<close>
end
'''


class ResidualVerifier:
    """One asynchronous verifier per inspector process, shared across redraws."""

    def __init__(self, *, isabelle: str | None = None, afp: str | None = None):
        self.isabelle = isabelle_executable(isabelle)
        self.afp = afp or os.environ.get("SPONG_AFP_THYS")
        self.pool = ThreadPoolExecutor(max_workers=1, thread_name_prefix="spong-isabelle")
        self.tracers = ThreadPoolExecutor(max_workers=1, thread_name_prefix="spong-hybrid")
        self.lock = Lock()
        self.jobs: dict[str, dict] = {}
        self.session = None
        # Only the single tracer worker accesses this cache. Keep the exact
        # inputs alive with each tree so object identities cannot be recycled.
        self._capture_trees = OrderedDict()

    def status(self, key: str) -> dict | None:
        with self.lock:
            job = self.jobs.get(key)
            return dict(job) if job else None

    def _update(self, key: str, **fields) -> None:
        with self.lock:
            self.jobs[key].update(fields)

    def start_capture(self, model, enumeration, saddle, direction, destination):
        """Queue an original-rung proof once the display tracer retains a capture."""
        if not (enumeration.morse and enumeration.psi_positive):
            return None
        identity = (model.alpha, model.beta, model.C, saddle.interval.mid,
                    direction, destination.interval.mid)
        key = sha256(repr(("trace capture", identity)).encode()).hexdigest()
        with self.lock:
            if key not in self.jobs:
                job = {
                    "id": key, "status": "tracing", "origin": "trace capture",
                    "scope": "original rung to capture", "saddle_b": saddle.b,
                    "direction": direction, "minimum_b": destination.b,
                }
                self.jobs[key] = job
                if self.isabelle is None:
                    job.update(status="unavailable", detail="Isabelle was not found.")
                else:
                    self.tracers.submit(self._trace_capture, key, model, enumeration,
                                        saddle, direction, destination)
        return key

    def _capture_tree(self, model, enumeration):
        key = id(model), id(enumeration)
        if key not in self._capture_trees:
            self._capture_trees[key] = (model, enumeration, merge_tree.build(model, enumeration))
            if len(self._capture_trees) > _CAPTURE_TREE_CACHE_SIZE:
                self._capture_trees.popitem(last=False)
        self._capture_trees.move_to_end(key)
        return self._capture_trees[key][2]

    def _trace_capture(self, key, model, enumeration, saddle, direction, destination):
        started = perf_counter()
        try:
            # Accept the original block immediately. Its checked exit edge is
            # the proof's initial set, independent of the sampled display stub.
            witness, _ = launch.first_fence_with_launch_retry(
                model, enumeration, saddle, direction, lambda _: True,
                available=lambda: perf_counter() - started < _CAPTURE_SECONDS)
        except launch.LaunchRefused as exc:
            self._update(key, status="unresolved", detail=str(exc),
                         trace_seconds=perf_counter()-started)
            return
        except (ArithmeticError, ValueError) as exc:
            self._update(key, status="failed", detail=str(exc))
            return
        rung = witness.rung
        self._update(key, original_rung=[[str(x) for x in point] for point in rung])
        setup = perf_counter()
        try:
            tree = self._capture_tree(model, enumeration)
        except (ArithmeticError, ValueError) as exc:
            self._update(key, status="failed", detail=str(exc))
            return
        tree_seconds = perf_counter() - setup
        self._update(key, merge_tree_seconds=tree_seconds)
        self._trace_from_rung(
            key, model, enumeration, saddle, direction, rung, started=started,
            destination=destination, witness=witness, tree=tree, tree_seconds=tree_seconds)

    def _submit_mixed_result(self, key, model, enumeration, saddle, direction, result, started,
                             *, tree, tree_seconds):
        traced = perf_counter()
        connection = result.connection
        fallback = result.fallback
        tails = connection.tails if isinstance(connection, close_trace.PartitionedConnection) else ()
        pieces = len(connection.fences) + sum(len(tail.fences) for tail in tails)
        oblique = sum(bool(f.chart.weight) for f in connection.fences)
        oblique += sum(bool(f.chart.weight) for tail in tails for f in tail.fences)
        self._update(key, status="checking", narrowed=connection.launch.narrowed,
                     pieces=pieces, proposals=connection.proposals,
                     continuation="close-pass" if fallback else None,
                     fallback_reason=fallback.reason if fallback else None,
                     primary_proposals=fallback.primary_proposals if fallback else connection.proposals,
                     primary_fences=fallback.primary_fences if fallback else None,
                     subsegments=len(tails), trace_seconds=traced-started-tree_seconds,
                     capture_method="direct_rung" if not pieces and not tails else "fences")
        try:
            minimum = close_trace.replay(model, enumeration, saddle, direction, connection, tree=tree)
        except Exception as exc:
            self._update(key, status="failed", detail=str(exc))
            return
        replayed = perf_counter()
        self._update(key, status="verified", minimum_b=minimum.b,
                     check_seconds=replayed-traced, isabelle_status="queued",
                     oblique_fences=oblique)
        try:
            from scripts import replay_mixed_connections

            name = "Inspector_Replay_" + key[:16]
            source, fence_data = replay_mixed_connections.packed_replay(
                model, enumeration, saddle, connection, name)
        except (ArithmeticError, ValueError, StopIteration) as exc:
            self._update(key, isabelle_status="unresolved", isabelle_detail=str(exc))
            return
        except Exception as exc:
            self._update(key, isabelle_status="failed", isabelle_detail=str(exc))
            return
        queued = perf_counter()
        self._update(key, isabelle_replay_format="packed" if fence_data is not None else "text",
                     isabelle_packet_seconds=queued-replayed)
        self.pool.submit(self._check, key, "", queued, started,
                         mixed=(source, replay_mixed_connections.MARKER, fence_data))

    def _trace_from_rung(self, key, model, enumeration, saddle, direction, rung, *,
                         started, destination, witness, tree, tree_seconds):
        def report_refusal(exc):
            self._update(key, hybrid_refusal=str(exc))

        def report_fallback(fallback):
            self._update(key, continuation="close-pass", fallback_reason=fallback.reason)

        try:
            result = close_trace.capture_at_launch(model, enumeration, witness, destination, tree=tree)
            if result is None:
                seconds = started + tree_seconds + _CAPTURE_SECONDS - perf_counter()
                dispatch = residual_trace.multi_chart_reason(
                    model, enumeration, rung, direction, destination=destination)
                if dispatch is not None:
                    self._update(key, chart_dispatch=dispatch)
                result = close_trace.trace_residual_first(
                    model, enumeration, saddle, direction, rung, seconds=seconds,
                    on_refusal=report_refusal, on_fallback=report_fallback, tree=tree,
                    mixed_reserve=_MIXED_RESERVE,
                    mixed_first=dispatch is not None)
            require_capture(result, model, enumeration, direction, rung, destination)
        except (mixed_trace.TraceRefused, launch.LaunchRefused) as exc:
            self._update(key, status="unresolved", detail=str(exc),
                         trace_seconds=perf_counter()-started-tree_seconds)
            return
        except Exception as exc:
            self._update(key, status="failed", detail=str(exc),
                         trace_seconds=perf_counter()-started-tree_seconds)
            return
        if isinstance(result, close_trace.TraceResult):
            self._update(key, kind="mixed_connection")
            self._submit_mixed_result(key, model, enumeration, saddle, direction, result, started,
                                      tree=tree, tree_seconds=tree_seconds)
            return
        packet, metrics = result
        captured = perf_counter()
        metrics["trace_seconds"] = captured-started-tree_seconds
        self._update(key, status="queued", target_b=list(map(float, map(Fraction, packet["target"]))),
                     **metrics)
        self.pool.submit(self._check, key, json.dumps(packet, separators=(",", ":")),
                         captured, started)

    def _check(self, key: str, encoded: str, queued: float,
               launched: float | None = None, *,
               mixed: tuple[str, str, str | None] | None = None) -> None:
        def update(**fields):
            if mixed is not None:
                fields = {f"isabelle_{name}": value for name, value in fields.items()}
            self._update(key, **fields)

        started = perf_counter()
        update(status="checking", queue_seconds=started-queued)
        if not self.isabelle or (self.session is None and not shutil.which(self.isabelle)):
            update(status="unavailable",
                   detail="Isabelle was not found. Set SPONG_ISABELLE to its executable.")
            return
        try:
            if self.session is None:
                try:
                    afp = _afp_directory(self.isabelle, self.afp)
                except (OSError, subprocess.TimeoutExpired) as exc:
                    update(status="unavailable", detail=f"Could not run Isabelle to locate the AFP: {exc}")
                    return
                if afp is None:
                    detail = ("SPONG_AFP_THYS does not point to an AFP installation."
                              if self.afp else
                              "AFP path unavailable. Set SPONG_AFP_THYS or register the AFP with Isabelle.")
                    update(status="unavailable", detail=detail)
                    return
                roots = [
                    str(afp), str(REPO / "isabelle"),
                    str(REPO / "isabelle/ode"),
                    str(REPO / "isabelle/witness"), str(REPO / "isabelle/residual"),
                    str(REPO / "isabelle/residual/replay"),
                ]
            name = "Inspector_Replay_" + key[:16]
            packet = json.loads(encoded) if mixed is None else {}
            if mixed is not None:
                source, marker, fence_data = mixed
            else:
                source = theory_text(packet, name)
            serialized = perf_counter()
            if self.session is None:
                self.session = IsabelleSession(self.isabelle, roots)
            prepared = perf_counter()
            with TemporaryDirectory(prefix="spong-residual-") as directory:
                Path(directory, name + ".thy").write_text(source)
                if mixed is not None:
                    if fence_data is not None:
                        from scripts.replay_mixed_connections import PACKED_FENCES_FILE

                        Path(directory, PACKED_FENCES_FILE).write_text(fence_data)
                    self.session.check(directory, name, marker, timeout=480)
                else:
                    self.session.check(directory, name)
            finished = perf_counter()
            update(status="verified", preparation_seconds=serialized-started,
                   session_setup_seconds=prepared-serialized,
                   check_seconds=finished-prepared, total_seconds=finished-queued,
                   from_launch_seconds=finished-launched if launched is not None else None)
        except ProofRejected as exc:
            update(status="rejected", detail=str(exc), total_seconds=perf_counter()-queued)
        except (OSError, RuntimeError, ValueError, TypeError, KeyError) as exc:
            update(status="failed", detail=str(exc), total_seconds=perf_counter()-queued)
            if self.session is not None:
                self.session.close()
                self.session = None

    def close(self) -> None:
        self.tracers.shutdown(wait=True, cancel_futures=True)
        self.pool.shutdown(wait=True, cancel_futures=True)
        if self.session is not None:
            self.session.close()


def matches_field(packet: dict, model) -> bool:
    return (model.alpha, model.beta, model.C) == (
        tuple(map(Fraction, packet["A"])), tuple(map(Fraction, packet["B"])),
        Fraction(packet["C"]))


def require_capture(result, model, enumeration, direction, rung, destination):
    """Bind live evidence to the retained display branch's original rung and fate."""
    if isinstance(result, close_trace.TraceResult):
        connection = result.connection
        if (connection.launch.narrowed or connection.launch.rung != rung
                or connection.launch.direction != direction):
            raise mixed_trace.TraceRefused("the continuation did not use the original checked rung")
        if enumeration.points[connection.minimum] is not destination:
            raise mixed_trace.TraceRefused("the checked continuation reached a different minimum")
        return

    packet, _ = result
    if (packet["cell"]["sign"] != direction
            or tuple(tuple(map(Fraction, point)) for point in packet["rung"]) != rung
            or not matches_field(packet, model)):
        raise mixed_trace.TraceRefused("the packet does not match the original checked rung and loss")
    lo, hi = map(Fraction, packet["target"])
    interval = destination.interval
    if not lo < interval.lo <= interval.hi < hi:
        polynomial = {"B": model.beta, "N": model.N, "H": model.critical_reduced}[destination.source]
        interval = sturm.refine(polynomial, interval, Fraction(1, 2**80))
        if not lo < interval.lo <= interval.hi < hi:
            raise mixed_trace.TraceRefused("the checked continuation reached a different minimum")
