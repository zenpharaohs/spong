"""Focused backend contracts for the interactive explorer demo."""

import subprocess
import warnings

import numpy as np
import pytest

from demos import cb_sampler, native_adam, thompson_moustaches
from demos.explorer import serve
from spong import stable_tails, zoo


def test_direct_original_rung_captures_share_exact_merge_tree(monkeypatch):
    from fractions import Fraction
    from threading import Event

    from demos.explorer.residual_verify import ResidualVerifier
    from spong import launch, merge_tree, sturm

    if not hasattr(launch._native, "FencePlan"):
        pytest.skip("the exact native checker is unavailable")
    f, g, _, spec, model_key = serve._resolve({"zoo": "linear-target-d17-thrash"})
    model = serve._model_for(model_key, f, g, spec)
    enumeration = sturm.enumerate_critical_points(model)
    saddle = min(enumeration.saddles, key=lambda p: abs(p.b + .862993))
    destinations = {1: min(enumeration.minima, key=lambda p: abs(p.b + .152718)),
                    -1: min(enumeration.minima, key=lambda p: abs(p.b + 1.003602))}
    build = merge_tree.build
    builds = []
    submitted = {}
    ready = Event()

    def record_build(m, e):
        builds.append((m, e))
        return build(m, e)

    def check(key, encoded, queued, started, *, mixed):
        submitted[key] = mixed
        if len(submitted) == len(destinations):
            ready.set()

    verifier = ResidualVerifier(isabelle="isabelle-test")
    monkeypatch.setattr(merge_tree, "build", record_build)
    monkeypatch.setattr(verifier, "_check", check)
    try:
        jobs = {direction: verifier.start_capture(model, enumeration, saddle, direction, dest)
                for direction, dest in destinations.items()}
        assert ready.wait(15), [verifier.status(key) for key in jobs.values()]
    finally:
        verifier.close()

    assert builds == [(model, enumeration)]
    for direction, key in jobs.items():
        status = verifier.status(key)
        witness, _ = launch.first_fence_with_launch_retry(
            model, enumeration, saddle, direction, lambda _: True)
        assert tuple(tuple(map(Fraction, end)) for end in status["original_rung"]) == witness.rung
        assert status["minimum_b"] == destinations[direction].b
        assert status["capture_method"] == "direct_rung"
        assert status["pieces"] == 0
        source, _, fence_data = submitted[key]
        assert fence_data is None
        assert 'where "fences = []"' in source
        assert "theorem rung_to_capture:" in source


def test_ordinary_capture_submits_original_mixed_rung_and_reuses_job(monkeypatch):
    from fractions import Fraction
    from threading import Event

    from demos.explorer.residual_verify import ResidualVerifier
    from spong import launch

    if not hasattr(launch._native, "FencePlan"):
        pytest.skip("the exact native checker is unavailable")
    verifier = ResidualVerifier()
    verifier.isabelle = "isabelle-test"
    submitted = {}
    event = Event()

    def check(key, encoded, queued, started, *, mixed):
        submitted[key] = mixed
        if mixed[2] is not None and len(mixed[2].splitlines()) > 1:
            event.set()

    monkeypatch.setattr(verifier, "_check", check)
    for name in ("_CACHE", "_TRACED", "_ENUM"):
        monkeypatch.setattr(serve, name, {})
    monkeypatch.setattr(serve, "_RESIDUAL", verifier)

    payload = {"zoo": "minimal-quartet"}
    try:
        preview = serve.compute({**payload, "stage": "preview"})
        final = serve.compute(payload)
        captures = {branch["residual_job"]: branch for branch in preview["branches"]
                    if branch["term"] == "capture" and branch["residual_job"]}
        assert captures
        assert {branch["residual_job"] for branch in final["branches"] if branch["residual_job"]} == set(captures)
        assert event.wait(10), [verifier.status(key) for key in captures]
    finally:
        verifier.close()

    f, g, _, spec, model_key = serve._resolve(payload)
    model = serve._model_for(model_key, f, g, spec)
    enumeration = serve._ENUM[model_key]
    for key, (source, _, fence_data) in submitted.items():
        branch = captures[key]
        status = verifier.status(key)
        saddle = next(p for p in enumeration.saddles if p.b == branch["saddle_b"])
        witness, _ = launch.first_fence_with_launch_retry(
            model, enumeration, saddle, branch["direction"], lambda _: True)
        assert status["origin"] == "trace capture"
        assert status["scope"] == "original rung to capture"
        assert tuple(tuple(map(Fraction, point)) for point in status["original_rung"]) == witness.rung
        assert status["minimum_b"] == branch["target"][1]
        assert "theorem rung_to_capture" in source
        if status["pieces"]:
            assert status["isabelle_replay_format"] == "packed"
            rows = [row.split(maxsplit=2) for row in fence_data.splitlines()]
            assert [int(index) for index, _, _ in rows] == list(range(len(rows)))
            assert sum(int(count) for _, count, _ in rows) == status["pieces"]
            assert 'external_file "mixed_fences.data"' in source
            assert f"Mixed_Packed_Data.load {len(rows)}" in source
            assert "fence_part_0_checked[THEN conjunct1]" in source
            assert "fence_part_0_checked[THEN conjunct2]" in source
            assert "MX_Fence (" not in source
            assert "C_def chain_out fence_part_" in source


def test_stable_growth_trims_an_unresolved_chord(monkeypatch):
    from spong import charts

    monkeypatch.setattr(charts, "_potential_rate_box_exit",
                        lambda *args, **kwargs:
                        ([(0.0, 0.0), (0.1, 0.0), (100.0, 0.0)],
                         "step_failure"))
    points, term = serve._grow_stable(
        object(), (0.0, 0.0), 0.02, 1000.0, None)
    assert points == [(0.1, 0.0)]
    assert term == "growth_geometry_failure"


def test_aborted_stable_growth_cannot_license_a_tail(monkeypatch):
    from types import SimpleNamespace
    from spong import model

    z = zoo.get("minimal-quartet")
    m = model.build(z.f, z.g, model.moments_normal01(
        2*max(len(z.f), len(z.g))+1))
    branch = SimpleNamespace(
        kind="stable", term="level_bar",
        Y=np.array([[0.0, 0.0], [0.001, 0.0]]),
        diag={"potential_rate_ascent": {"geometric_ds": 0.004}})
    portrait = SimpleNamespace(branches=[branch], box=(-1, 1, -1, 1))
    enumeration = SimpleNamespace(points=[SimpleNamespace(a=0.0, b=0.0)])
    monkeypatch.setattr(stable_tails, "_grow_stable",
                        lambda *args, **kwargs:
                        ([(0.002, 0.0)], "abort_step_failure"))
    tail = serve._j_tails(m, portrait, 1.0, enumeration=enumeration)[0]
    assert tail["sector"] is None
    assert tail["points"] == []
    assert tail["reason"] == "stable growth stopped at abort_step_failure"
    branch.term = "abort_step_failure"
    trace_tail = serve._j_tails(
        m, portrait, 1.0, enumeration=enumeration)[0]
    assert trace_tail["sector"] is None
    assert trace_tail["reason"] == "stable trace stopped at abort_step_failure"


@pytest.mark.parametrize("sign, offset", [(1.0, -6.6e-12), (-1.0, -4.1e-13)])
def test_branch_pinned_on_a_tall_ridge_gets_its_pinned_tail(sign, offset):
    """linear-target-d17-thrash: A ~ 1.5e18 at the attracting root rho near
    -5.035 puts the nullcline's offset from rho below binary64's resolution of
    rho.  The offsets are the end points the tracer reaches on the two arms."""
    from types import SimpleNamespace
    from spong import model

    z = zoo.get("linear-target-d17-thrash")
    degree = max(len(z.f), len(z.g))-1
    m = model.build(z.f, z.g, zoo.moments_for(z, 2*degree+1))
    rho = min((r for r, attracting in serve._traps(m) if attracting),
              key=lambda r: abs(r+5.035))
    a = np.geomspace(3.131, 10.74, 200)
    b = rho+offset-5.5e-9*(a[0]/a)**6
    branch = SimpleNamespace(kind="stable", term="level_bar",
                             Y=np.column_stack((sign*a, b)), diag={})
    portrait = SimpleNamespace(branches=[branch], box=(-20, 20, -20, 20))
    tail = serve._j_tails(m, portrait, float(degree))[0]
    assert tail["sector"] == "pinned"
    assert tail["trap"] == rho
    assert tail.get("reason") is None
    assert sign*tail["points"][-1][0] >= 3e3
    assert abs(tail["points"][-1][1]-rho) < 1e-9


@pytest.mark.parametrize("name", ["quadratic-stiff", "near-slide-d2"])
def test_final_stage_reuses_the_preview_and_reaches_the_same_portrait(name, monkeypatch):
    from spong import atlas, model, portrait, sturm

    z = zoo.get(name)
    degree = max(len(z.f), len(z.g))-1
    m = model.build(z.f, z.g, zoo.moments_for(z, 2*degree+1))
    fresh = portrait.certified_compute(m)
    enumeration = sturm.materialize_stubs(m, sturm.enumerate_critical_points(m))
    display = atlas.compute_box(m, enumeration)
    preview = portrait.compute(m, _enumeration=enumeration, _display_view=display,
                               _skip_audit=True)

    def no_second_stub_build(*args, **kwargs):
        raise AssertionError("stubs were already built")

    def no_second_trace(*args, **kwargs):
        raise AssertionError("branches were already traced")

    monkeypatch.setattr(sturm, "materialize_stubs", no_second_stub_build)
    monkeypatch.setattr(portrait, "_trace_branches", no_second_trace)
    reused = portrait.certified_compute(m, _enumeration=enumeration,
                                        _branches=preview.branches)
    assert reused.ledger["topology"]["status"] == fresh.ledger["topology"]["status"]
    assert len(reused.branches) == len(fresh.branches)
    for a, b in zip(reused.branches, fresh.branches):
        assert a.kind == b.kind and a.term == b.term
        assert np.array_equal(a.Y, b.Y)


def test_inspector_stages_compute_tails_once(monkeypatch):
    calls = []
    tails = serve._j_tails
    monkeypatch.setattr(serve, "_j_tails",
                        lambda *a, **k: (calls.append(1), tails(*a, **k))[1])
    for cache in (serve._CACHE, serve._TAILS, serve._TRACED, serve._ENUM):
        cache.clear()
    preview = serve.compute({"zoo": "quadratic-stiff", "stage": "preview"})
    final = serve.compute({"zoo": "quadratic-stiff", "stage": "final"})
    assert calls == [1]
    assert preview["status"] == "not_audited" and final["status"] == "certified"
    assert final["tails"] == preview["tails"] and final["branches"] == preview["branches"]


class _FakeContinuousBernoulliBank:
    def __init__(self, n_arms, seed=0, library=None):
        self.n_arms = n_arms
        self.library_path = "/fake/libcb_core"

    def draw_all(self):
        return np.arange(self.n_arms, 0, -1, dtype=float)

    def update(self, arm, observation):
        pass

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, traceback):
        pass


def test_png_export_redraws_live_portrait_and_backbone_at_two_x():
    page = serve.PAGE.read_text(encoding="utf-8")
    assert 'id="exportPng"' in page
    assert 'id="exportStatus" role="status" aria-live="polite"' in page
    assert "let renderScale = 1;" in page
    assert "cP.width = saved.pw * scale" in page
    assert "cB.width = saved.bw * scale" in page
    assert "drawPortrait();\n    drawBone();" in page
    assert "ctx.drawImage(cP" in page
    assert "ctx.drawImage(cB" in page
    assert '"image/png"' in page
    assert "link.download = filename" in page
    assert "S.lastBody && S.lastBody.zoo" in page
    assert "WALL.atWall" in page


def test_portrait_has_no_selection_ring_or_gesture_zoom():
    page = serve.PAGE.read_text(encoding="utf-8")
    assert "xP.arc(sx, sy, 5" not in page
    assert 'const p = toModel(e), k = e.deltaY > 0' not in page
    assert '#cPort{touch-action:none}' in page
    assert 'cP.addEventListener("wheel", e =>' in page
    assert "if (e.ctrlKey && e.cancelable) e.preventDefault();" in page
    assert '["gesturestart", "gesturechange"]' in page


def test_wall_slider_starts_at_exact_stored_wall_coordinate():
    page = serve.PAGE.read_text(encoding="utf-8")
    assert 'id="lam" type="range" min="0" max="1" step="any"' in page
    assert page.count('els("lam").value = WALL.wall;') == 2
    assert "Math.round(1000 * t)" not in page
    assert "wall_limit: !!WALL.atWall" in page
    assert 'kind": "stable_unstable"' in serve.Path(serve.__file__).read_text(encoding="utf-8")
    assert 'css("--connection")' in page
    assert 'endRadius:equal ? 0 : 1.8' in page
    assert 'markerEndpoint:!equal' in page
    assert 'xP.fillStyle = marker.color' in page
    assert 'markerRing' not in page

    wall = zoo.get_wall_family("nonnearest-saddle-connection")
    f, g, view, spec, _ = serve._resolve({"wall": wall.name})
    base = zoo.get(wall.base_case)
    root = np.sqrt(wall.wall_parameter)
    assert f == pytest.approx(np.asarray(base.f) / root)
    assert g == pytest.approx(np.asarray(base.g) * root)
    assert view == wall.default_view
    assert spec == {"kind": base.moment_dist}


def test_separated_linear_family_is_exactly_resolved_for_the_inspector():
    f, g, view, spec, _ = serve._resolve({
        "separated_linear": {"degree": 4, "separation": "30"}})
    assert f == [1, 1]
    assert view is None
    assert spec == {"kind": "uniform01"}
    m = serve.model.build(f, g, serve.model.moments_uniform01(9))
    assert serve.sturm.count_roots(m.critical_reduced) == 14


def test_separated_linear_family_controls_are_present():
    page = serve.PAGE.read_text(encoding="utf-8")
    assert 'id="advSeparated"' in page
    assert 'id="sepDegree"' in page
    assert 'id="sepScale"' in page
    assert 'id="loadSeparated"' in page
    assert 'separated_linear: separated' in page


def test_wall_limit_snaps_model_and_serializes_common_orbit(monkeypatch):
    from types import SimpleNamespace

    wall = zoo.get_wall_family("nonnearest-saddle-connection")
    literal = np.nextafter(wall.wall_parameter, np.inf)
    exact = serve._resolve({
        "wall": wall.name, "lam": literal, "wall_limit": True})
    ordinary = serve._resolve({"wall": wall.name, "lam": literal})
    assert exact[0] != ordinary[0]

    source = SimpleNamespace(a=1.0, b=wall.source_b)
    target = SimpleNamespace(a=2.0, b=wall.target_b)
    original = SimpleNamespace(model=object())
    display = SimpleNamespace()
    monkeypatch.setattr(
        serve.saddle_wall, "critical_near",
        lambda p, b: source if b == wall.source_b else target)
    unstable = SimpleNamespace(
        kind="unstable",
        Y=np.array([[source.a, source.b], [1.5, 0.0], [target.a, target.b]]),
        diag={"saddle_b": wall.source_b,
              "unstable_direction": wall.unstable_direction})
    stable = SimpleNamespace(
        kind="stable",
        Y=np.array([[target.a, target.b], [source.a, source.b]]),
        diag={"saddle_b": wall.target_b, "stable_sign": -1})
    original.branches = [unstable, stable]
    monkeypatch.setattr(
        serve.saddle_wall, "wall_limit_portrait",
        lambda p, family, connection: (display, {"removed": [3, 7]}))

    result, connections, diagnostics = serve._geometric_wall_limit(
        {"wall": wall.name, "wall_limit": True}, original)
    assert result is display
    assert connections == [{
        "kind": "stable_unstable",
        "label": "saddle connection (Wu = Ws)",
        "source_b": wall.source_b,
        "target_b": wall.target_b,
        "n_traced": 3,
        "points": [[1.0, wall.source_b], [1.5, 0.0],
                   [2.0, wall.target_b]],
        "numerical_miss": 0.0,
    }]
    assert diagnostics["geometry_method"] == "geometric wall limit"
    assert diagnostics["parameter"] == wall.wall_parameter

    # At ANY Lambda the pair is identified on the ordinary portrait and the
    # closest approaches are reported, so the viewer can print how near the
    # two continuations come rather than leave it to the eye.
    pair = serve._wall_pair({"wall": wall.name}, original)
    assert pair["source_unstable"] == 0
    assert pair["target_stable"] == 1
    assert pair["unstable_to_target"] == 0.0
    assert pair["stable_to_source"] == 0.0
    assert pair["closest_index"] == 2
    assert serve._wall_pair({}, original) is None


def test_allocator_endpoint_uses_active_empirical_portrait_and_visible_view(
        monkeypatch):
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "ContinuousBernoulliBank",
        _FakeContinuousBernoulliBank)
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "resolve_library",
        lambda library=None, auto_build=False: "/fake/libcb_core")
    serve._MODELS.clear()
    result = serve.allocator({
        "f": [1.0, -0.5],
        "g": [0.25, 1.0],
        "moments": {"kind": "empirical", "samples": [-1.0, 0.25, 1.5]},
        "view": [-4.0, 4.0, -4.0, 4.0],
        "allocation_view": [-0.5, 0.75, -1.25, 1.0],
        "starts": 3,
        "rounds": 6,
        "chunk_steps": 1,
        "batch_size": 4,
        "method": "adam",
        "schedule": "constant",
        "learning_rate": 0.001,
        "time_limit_sec": 7,
        "seed": 43,
    })
    assert result["format"] == "spong-equal-thompson-traces-v1"
    assert result["allocation_view"] == [-0.5, 0.75, -1.25, 1.0]
    assert result["configuration"]["distribution"] == "empirical"
    assert result["configuration"]["cb_library"] == "/fake/libcb_core"
    assert result["configuration"]["time_limit_sec"] == 7
    assert result["configuration"]["uniform_workers"] == 1
    assert result["configuration"]["replayed_bandit_chunks"] == 4
    assert result["configuration"]["extended_bandit_chunks"] == 2
    assert result["configuration"]["optimizer_backend"] == (
        "native-adam" if native_adam.available() else "python")
    assert result["equal"]["allocations"] == [2, 2, 2]
    assert result["thompson"]["allocations"] == [1, 1, 4]
    assert result["equal"]["executed_optimizer_steps"] == 6
    assert result["thompson"]["executed_optimizer_steps"] == 6
    histogram = result["work_loss_histogram"]
    assert histogram["equal"]["total_steps"] == 6
    assert histogram["thompson"]["total_steps"] == 6
    for policy in ("equal", "thompson"):
        h = histogram[policy]
        assert sum(h["steps"])+h["zero_steps"]+h["nonfinite_steps"] == 6
    assert result["equal"]["terminated_arms"] == 0
    assert result["thompson"]["terminated_arms"] == 0
    assert len(result["equal"]["traces"]) == 3
    assert all(trace["points"] for trace in result["thompson"]["traces"])
    assert result["thompson"]["traces"][2]["plotted_points"] > (
        result["equal"]["traces"][2]["plotted_points"])
    assert all(trace["termination"] is None
               for trace in result["thompson"]["traces"])
    assert all(not trace["mark_start"]
               for trace in result["equal"]["traces"])
    assert all(trace["mark_start"]
               for trace in result["thompson"]["traces"])
    assert all(not trace["mark_end"] for trace in result["equal"]["traces"])
    assert all(trace["mark_end"] for trace in result["thompson"]["traces"])
    assert max(trace["width"] for trace in result["equal"]["traces"]) \
        > max(trace["width"] for trace in result["thompson"]["traces"])
    assert max(trace["opacity"] for trace in result["equal"]["traces"]) \
        < max(trace["opacity"] for trace in result["thompson"]["traces"])


def test_allocator_exposes_exact_fisher_gn_costs(monkeypatch):
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "ContinuousBernoulliBank",
        _FakeContinuousBernoulliBank)
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "resolve_library",
        lambda library=None, auto_build=False: "/fake/libcb_core")
    serve._MODELS.clear()
    result = serve.allocator({
        "f": [1.0, -0.5], "g": [0.25, 1.0],
        "moments": {"kind": "empirical", "samples": [-1.0, 0.25, 1.5]},
        "view": [-1.0, 1.0, -1.0, 1.0], "starts": 3,
        "rounds": 6, "chunk_steps": 1, "batch_size": 4,
        "method": "fisher-gn-exact", "learning_rate": None,
        "time_limit_sec": 7, "seed": 43,
    })
    assert result["configuration"]["optimizer_backend"] == "python-fisher-gn-exact"
    assert result["configuration"]["learning_rate_mode"] == "line-search"
    assert result["configuration"]["line_search_scope"] == "population"
    assert result["equal"]["batch_evaluations"] == 0
    assert result["equal"]["objective_evaluations"] > 0


def test_allocator_retires_enumerated_minima_and_keeps_stepwise_learning_curves(
        monkeypatch):
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "ContinuousBernoulliBank",
        _FakeContinuousBernoulliBank)
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "resolve_library",
        lambda library=None, auto_build=False: "/fake/libcb_core")
    result = serve.allocator({
        "f": [1.0, -0.5], "g": [0.25, 1.0],
        "moments": {"kind": "empirical", "samples": [-1.0, 0.25, 1.5]},
        "view": [-1.0, 1.0, -1.0, 1.0], "starts": 3,
        "rounds": 20, "chunk_steps": 2, "batch_size": 4,
        "method": "fisher-gn-exact", "retire_local_minima": True,
        "time_limit_sec": 7, "seed": 43,
    })
    assert result["configuration"]["retire_local_minima"]
    for policy in ("equal", "thompson"):
        assert result[policy]["retired_minima_arms"] >= 1
        for trace in result[policy]["traces"]:
            curve = trace["learning_curve"]
            assert curve
            assert curve[0][0] == 1
            assert curve[-1][0] == trace["executed_steps"]
            assert all(second[0] > first[0]
                       for first, second in zip(curve, curve[1:]))
            assert trace["last_loss"] == pytest.approx(
                trace["loss_history"][-1][1])
            if trace["termination"] == "local_minimum":
                assert result[policy]["final_observations"][trace["arm"]] < 1


def test_allocator_endpoint_audit_resolves_tree_then_irk():
    result = serve.allocator_endpoint_audit({
        "separated_linear": {"degree": 4, "separation": "30"},
        "audit_time_limit_sec": 5,
        "endpoints": [
            {"policy": "equal", "arm": 0,
             "point": [2.0477800359e-9, -0.59355487461]},
            {"policy": "thompson", "arm": 0,
             "point": [1e-9, -0.55]},
            {"policy": "initial", "arm": 1,
             "point": [4.433035996264746e-39, -4064635598.3658843]},
        ],
    })
    direct, continued, escape = result["outcomes"]
    assert direct["method"] == "exact_merge_tree"
    assert direct["irk_steps"] == 0
    assert continued["method"] == "irk8_gl_merge_tree"
    assert continued["irk_steps"] > 0
    assert continued["final_loss"] == pytest.approx(direct["final_loss"])
    assert escape["fate"] == "escape"
    assert escape["method"] == "exact_merge_tree"
    assert escape["final_loss"] == pytest.approx(1.1233333333333333)
    low, high = result["ultimate_loss_range"]
    assert 0 < low <= direct["final_loss"] <= high
    assert low <= escape["final_loss"] <= high


def test_allocator_endpoint_reports_numerical_terminations_without_warnings(
        monkeypatch):
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "ContinuousBernoulliBank",
        _FakeContinuousBernoulliBank)
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "resolve_library",
        lambda library=None, auto_build=False: "/fake/libcb_core")
    serve._MODELS.clear()
    with warnings.catch_warnings():
        warnings.simplefilter("error", RuntimeWarning)
        result = serve.allocator({
            "f": [1.0],
            "g": [0.0, 0.0, 0.0, 1.0],
            "moments": {"kind": "empirical", "samples": [2.0]},
            "view": [-1.0, 1.0, -1.0, 1.0],
            "allocation_view": [0.5, 1.5, 1e200, 1.1e200],
            "starts": 2,
            "rounds": 4,
            "chunk_steps": 2,
            "batch_size": 4,
            "method": "adam",
            "schedule": "constant",
            "learning_rate": 0.001,
            "seed": 47,
        })
    for policy in (result["equal"], result["thompson"]):
        assert policy["terminated_arms"] == 2
        assert policy["executed_optimizer_steps"] == 0
        assert policy["final_observations"] == [1.0, 1.0]
        assert all(trace["termination"] == "nonfinite_gradient"
                   for trace in policy["traces"])
        assert all(len(trace["points"]) == 1 for trace in policy["traces"])
    for policy in ("equal", "thompson"):
        h = result["work_loss_histogram"][policy]
        assert h["total_steps"] == 0
        assert sum(h["steps"])+h["zero_steps"]+h["nonfinite_steps"] == 0


def test_allocator_endpoint_enforces_interactive_time_limit(monkeypatch):
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "ContinuousBernoulliBank",
        _FakeContinuousBernoulliBank)
    monkeypatch.setattr(
        thompson_moustaches.cb_sampler, "resolve_library",
        lambda library=None, auto_build=False: "/fake/libcb_core")
    ticks = iter((100.0, 102.0))
    monkeypatch.setattr(serve.time, "perf_counter", lambda: next(ticks))
    serve._MODELS.clear()
    with pytest.raises(TimeoutError, match="interactive time limit"):
        serve.allocator({
            "f": [1.0, 1.0],
            "g": [1.0, 1.0],
            "moments": {"kind": "uniform01"},
            "view": [-1.0, 1.0, -1.0, 1.0],
            "allocation_view": [-1.0, 1.0, -1.0, 1.0],
            "starts": 1,
            "rounds": 1,
            "chunk_steps": 1,
            "batch_size": 1,
            "method": "adam",
            "schedule": "constant",
            "learning_rate": 0.001,
            "time_limit_sec": 1,
            "seed": 53,
        })


def test_isolated_allocator_kills_worker_stuck_past_deadline(monkeypatch):
    class StuckWorker:
        def __init__(self):
            self.killed = False

        def communicate(self, payload=None, timeout=None):
            if not self.killed:
                raise subprocess.TimeoutExpired("allocator", timeout)
            return "", ("SPONG_ALLOCATOR_PHASE=uniform trajectory computation\n"
                        "unrelated diagnostic\n")

        def kill(self):
            self.killed = True

    worker = StuckWorker()
    monkeypatch.setattr(serve.subprocess, "Popen", lambda *a, **k: worker)
    with pytest.raises(TimeoutError, match=(
            "hard interactive time limit.*uniform trajectory computation")):
        serve.isolated_allocator({"time_limit_sec": 1})
    assert worker.killed


@pytest.mark.parametrize("design", ["blue-noise", "low-discrepancy"])
def test_wide_allocator_avoids_posterior_endpoint_stall(design):
    try:
        cb_sampler.resolve_library(auto_build=True)
    except ValueError:
        pytest.skip("continuous-Bernoulli core unavailable")
    view = [-52.14, 51.09, -17.39, 46.48]
    result = serve.isolated_allocator({
        "f": [1, -4, 4, 1], "g": [-3, 1, 0, -2],
        "moments": {"kind": "uniform01"},
        "view": view, "allocation_view": view,
        "method": "adam", "schedule": "inverse-sqrt",
        "learning_rate": "auto", "design": design,
        "starts": 128, "rounds": 3200, "chunk_steps": 10,
        "batch_size": 32, "seed": 1729, "time_limit_sec": 5,
    })
    assert result["observation"] == "renormalized"
    assert result["thompson"]["pulls"] == 3200
    assert result["thompson"]["most_allocated_arms"][0] != 0
    assert result["configuration"]["observation_calibration"]["renormalizations"] > 0


def test_two_connection_candidate_exact_model_and_independent_shots():
    from fractions import Fraction
    case = zoo.get_numerical_connection("two-independent-connections")
    assert case.name not in zoo.names()  # not an ordinary certified portrait
    f, g, _, spec, _ = serve._resolve({"zoo": case.name})
    assert all(isinstance(x, Fraction) for x in f + g)
    assert tuple(serve.moment_vector(spec, 5)) == (1, 0, Fraction(1, 2), 0, Fraction(1, 3))
    result = serve.compute({"zoo": case.name})
    assert result["status"] == "numerical_connection_candidate"
    assert result["enumeration"]["morse"]
    assert result["enumeration"]["psi_positive"]
    assert result["enumeration"]["n_saddle"] == 4
    assert result["enumeration"]["n_min"] == 3
    assert len(result["branches"]) == 12
    assert len(result["wall_connections"]) == 2
    assert all(0 < p["gap"] < 1e-11 for p in result["candidate"]["pairs"])
    for connection in result["wall_connections"]:
        assert connection["kind"] == "stable_unstable"
        assert connection["points"][0][1] == pytest.approx(connection["source_b"])
        assert connection["points"][-1][1] == pytest.approx(connection["target_b"])
        assert not any(b["kind"] == "unstable" and
                       b["saddle_b"] == connection["source_b"] and
                       b["direction"] == (1 if connection["source_b"] > 0 else -1)
                       for b in result["branches"])
    assert result["tails"]
    assert result["varf"] > 0


@pytest.mark.parametrize('name', ['two-independent-connections', 'two-asymmetric-connections',
                                # 84 s alone, and the only case carrying its
                                # own structural assertions (9 critical
                                # points, asymmetric minima), which therefore
                                # run under -m heavy.
                                pytest.param('two-strongly-asymmetric-connections',
                                             marks=pytest.mark.heavy)])
def test_candidate_rheostat_separates_both_pairs_and_restores_center(name):
    case = zoo.get_numerical_connection(name)
    below = serve.compute({'zoo': name, 'candidate_lam': '1.28'})
    above = serve.compute({'zoo': name, 'candidate_lam': '1.34'})
    center = serve.compute({'zoo': name})
    assert below['f'] != above['f']
    ordinary_count = 20 if name == 'two-strongly-asymmetric-connections' else 16
    assert len(below['branches']) == len(above['branches']) == ordinary_count
    assert not below['wall_connections'] and not above['wall_connections']
    assert below['tails'] and above['tails']
    assert len(center['wall_connections']) == 2
    assert len(center['branches']) == ordinary_count - 4
    for lo, hi, mid in zip(below['candidate']['pairs'], above['candidate']['pairs'],
                            center['candidate']['pairs']):
        assert lo['delta_b'] * hi['delta_b'] < 0
        assert lo['gap'] > 1e-3 and hi['gap'] > 1e-3
        assert mid['gap'] < 1e-11
    assert center['candidate']['parameter'] == case.parameter
    assert center['enumeration']['morse'] and center['enumeration']['psi_positive']
    if name != 'two-independent-connections':
        m = case.build()
        assert any(m.beta[k] for k in range(1, len(m.beta), 2))
        assert center['candidate']['pairs'][0]['level'] != center['candidate']['pairs'][1]['level']
    if name == 'two-strongly-asymmetric-connections':
        assert center['enumeration']['n_critical'] == 9
        assert center['enumeration']['n_min'] == 4
        assert center['enumeration']['n_saddle'] == 5
        minima = [p for p in center['critical'] if p['kind'] == 'min']
        left = min(minima, key=lambda p: abs(p['b'] + .91))
        right = min(minima, key=lambda p: abs(p['b'] - .75))
        assert abs(right['a']) > 2 * abs(left['a'])
    for invalid in ('0', '-1', 'nan', 'Infinity', '11'):
        with pytest.raises(ValueError):
            serve._resolve({'zoo': name, 'candidate_lam': invalid})


def test_absolute_x_moments_sampling_and_allocator(monkeypatch):
    from fractions import Fraction
    from demos.optimizers import BatchGradient
    from spong.model import moments_absolute_x
    assert moments_absolute_x(9) == (1, 0, Fraction(1, 2), 0, Fraction(1, 3),
                                     0, Fraction(1, 4), 0, Fraction(1, 5))
    # Midpoint quadrature in probability space checks the actual sampling law.
    class UniformMidpoints:
        def random(self, n):
            return (np.arange(n) + .5) / n
    batch = BatchGradient([1, 1], [1, 1], 10000, UniformMidpoints(),
                          distribution="absolute_x")
    xs = batch._draw()
    assert np.all(np.abs(xs) <= 1)
    assert np.mean(xs) == pytest.approx(0, abs=1e-14)
    assert np.mean(xs**2) == pytest.approx(.5, abs=1e-14)
    assert np.mean(xs**4) == pytest.approx(1/3, abs=1e-8)
    monkeypatch.setattr(thompson_moustaches.cb_sampler, "ContinuousBernoulliBank",
                        _FakeContinuousBernoulliBank)
    monkeypatch.setattr(thompson_moustaches.cb_sampler, "resolve_library",
                        lambda **kwargs: "/fake/libcb_core")
    for selected in ({"f": [1, 1], "g": [1, 1], "moments": {"kind": "absolute_x"}},
                     {"zoo": "two-asymmetric-connections", "candidate_lam": "1.28"}):
        result = serve.allocator(dict(selected, allocation_view=[-.5,.5,-1,1],
            starts=2, rounds=2, chunk_steps=1, batch_size=8, method="adam",
            schedule="constant", learning_rate=.001, time_limit_sec=7, seed=43))
        assert result["configuration"]["distribution"] == "absolute_x"
        assert result["equal"]["executed_optimizer_steps"] == 2
        assert result["thompson"]["executed_optimizer_steps"] == 2
