"""Fan ladders: exact fences on either side of a traced unstable branch.

    python scripts/fan_ladder.py near-slide-d2
    python scripts/fan_ladder.py minimal-quartet --branch 5 --max-cells 300
    python scripts/fan_ladder.py --all --out out/fan-ladder.jsonl --resume

THE IDEA

The integration fan: beside the orbit through a point, take the orbits
through neighbouring points of the same level curve of L.  Orbits cannot
cross, so each neighbour stays on the side it started on.  Two neighbours,
one on each side, sandwich the orbit between them.

A traced neighbour is not an orbit, so it cannot be used as a wall as it
stands.  Here each neighbour supplies the SHAPE of a wall, and exact
arithmetic decides whether the wall holds:

  * the neighbour is carried from loss level to loss level by the backend's
    potential-rate stepper, starting from the wall's own last vertex;
  * the wall is the neighbour's path, opened outward at a small angle eps and
    written as cubic Hermite arcs through binary64 nodes (end tangents along
    the field, turned outward by eps);
  * for every arc p(s), 0 <= s <= 1, two univariate polynomials with rational
    coefficients are formed exactly,
        inward      p'(s) x F(p(s))    one strict sign on [0, 1]
                                       (+ on the right wall, - on the left),
        descending  p'(s) . F(p(s))    > 0 on [0, 1],
    with F = -grad L.  Their signs on [0, 1] are decided by the backend
    (spong/spong_fence.h: Bernstein coefficients in GMP integers, exact
    subdivision; undecided is failure).  "Inward" says the flow crosses the
    wall from outside to inside; "descending" says L falls strictly along the
    wall, so the wall meets each level curve once.

The rungs of the ladder are level curves of L.  Every orbit crosses them
downward, so they need no test.

THE GRAPH CHART

Where the flow contracts hard onto the branch (a stiff stretch along the
backbone, the last approach to a minimum) a neighbour started off the branch
cannot be carried, and need not be.  There the branch is a graph y = h(x)
over one coordinate x (b, or a), and the walls are the graphs y = h(x) +- e(x):
h is the cubic Hermite interpolant of the trace's own vertices and e is
linear on the cell.  The exact test is the same one, p' x F(p) of one strict
sign along each wall, now with the coordinate x as the parameter; the two
ends of the cell are segments x = const, tested for the flow crossing them
forward.  This is the differential-inequality form of the fences
(isabelle/Fence.thy, graph_funnel).  The ladder tries the fan first and
falls back to the graph chart cell by cell, handing the window across.

A RUN is a maximal sequence of consecutive cells that all pass.  Within a
run of fan cells each wall is one continuous curve: consecutive arcs share
their end points exactly, and so do consecutive graph cells in one chart.
Where the chart changes the old window is placed inside the new one in
binary64 only; that join is not yet an exact test.  When a fan cell fails at
the coarsest setting the backend first refines the carry (more substeps) and
then widens the angle, then tries the graph chart; if that fails too the run
ends and the walls are seeded again at the next vertex.

WHAT THIS IS NOT

Reporting only.  Nothing here certifies a portrait.

  * The orbit lemma behind the conditions is machine-checked for straight
    fences between two loss levels (isabelle/Fence.thy, level_band_cell).
    The corresponding lemma for curved arcs is not written yet.
  * Run from here the walls are seeded around a vertex of the trace, after
    the first --skip vertices; nothing then ties them to the branch itself.
    scripts/launch_block.py starts the same ladder from the exit edge of a
    launch block at the saddle instead.
  * The last --tail vertices (the arrival) of each branch are left out.
  * Stable branches are not treated.

Two entries of the report are binary64 readings, not proofs.  "trace
inside" is the fraction of levels at which the trace vertex lies between
the two walls.  "both walls reach the basin", for a branch that ends at a
minimum, says that the first run starts at the first cell and that both of
its walls end below the level of the lowest saddle next to that minimum,
between those saddles in b: inside the sublevel component that holds that
minimum and no other critical point.

The ladder is made and decided in the backend: the proposals in binary64
with a fixed arithmetic (spong/spong_ladder.h), the graph chart's fences in
rational arithmetic and every sign exactly (spong/spong_fence.h).  This
script hands over a trace, watches the clock (--seconds stops a branch that
runs over its budget) and reports.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from fractions import Fraction
from math import gcd
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from spong import _native  # noqa: E402
from spong import model, portrait, zoo  # noqa: E402

if not hasattr(getattr(_native, "FencePlan", None), "ladder"):
    raise SystemExit("the ladder is in the backend (spong/spong_ladder.h); "
                     "rebuild the extension: pip install -e .")

RIGHT, LEFT = +1, -1


class Field:
    """The descent field F = -grad L of a model as the backend holds it: the
    exact polynomials A and B in a fence plan, and the binary64 kernel."""

    def __init__(self, m):
        self.A = [Fraction(c) for c in m.alpha]
        self.B = [Fraction(c) for c in m.beta]
        self.C = float(m.C)
        self.kernel = getattr(m, "_native_kernel", None)
        if self.kernel is None:
            raise SystemExit("fan_ladder needs the native kernel (build the extension)")
        self.plan = _native.FencePlan(*_integers(self.A), *_integers(self.B))

    def loss(self, q) -> float:
        return float(self.kernel.loss(float(q[0]), float(q[1]), self.C))

    def descent(self, q) -> np.ndarray:
        g = self.kernel.gradient(float(q[0]), float(q[1]))
        return -np.asarray(g, float)


def _integers(poly):
    """A rational polynomial as integer numerators over one denominator."""
    den = 1
    for c in poly:
        den = den*c.denominator//gcd(den, c.denominator)
    return [int(c*den) for c in poly], den


# ---------------------------------------------------------------- ladder --- #

def ladder(fld: Field, Y, *, skip: int, tail: int, max_cells: int, gap: float,
           order: int, seconds: float, walls=None, pieces=None) -> dict:
    """The ladder over Y[skip : len(Y) - tail], made and decided in the
    backend a cell at a time (spong/spong_ladder.h); this loop watches the
    clock.  With ``walls`` (two points, keyed RIGHT and LEFT) the first cell
    starts from those wall vertices instead of a seed around the trace: that
    is how a launch block hands its exit window on (scripts/launch_block.py).
    A list given as ``pieces`` receives what the ladder accepted."""
    t0 = time.time()
    pair = None
    if walls is not None:
        pair = tuple((float(walls[s][0]), float(walls[s][1])) for s in (RIGHT, LEFT))
    lad = fld.plan.ladder(fld.kernel, fld.C, np.ascontiguousarray(Y, dtype=float),
                          int(skip), int(tail), int(max_cells), float(gap),
                          int(order), pair)
    truncated = False
    while not lad.done:
        if time.time() - t0 > seconds:
            truncated = True
            break
        lad.advance(1)
    rec = lad.record()
    if pieces is not None:
        pieces.extend(lad.pieces())
    if "note" not in rec:
        rec["truncated"] = truncated
        rec["seconds"] = round(time.time() - t0, 2)
    return rec


def portrait_of(name: str):
    z = zoo.get(name)
    f = [float(x) for x in z.f]
    g = [float(x) for x in z.g]
    m = model.build(f, g, zoo.moments_for(z, 2*max(len(f), len(g)) - 1))
    view = tuple(z.default_view) if z.default_view else None
    return m, portrait.compute(m, view=view, _skip_audit=True)


def capture_level(m, p, fld: Field, end) -> dict | None:
    """For a branch that ends at a minimum: the level below which the
    sublevel component around that minimum holds no other critical point.
    A binary64 reading of the exact enumeration, for the report only."""
    pts = sorted(p.enumeration.points, key=lambda q: float(q.b))
    mins = [i for i, q in enumerate(pts) if q.kind == "min"]
    if not mins:
        return None
    i = min(mins, key=lambda j: math.hypot(float(pts[j].a) - end[0], float(pts[j].b) - end[1]))
    value = lambda q: fld.loss((float(q.a), float(q.b)))          # noqa: E731
    bars = [value(pts[j]) for j in (i - 1, i + 1) if 0 <= j < len(pts)]
    if i == 0 or i == len(pts) - 1:
        try:
            from spong import merge_tree
            inf = merge_tree.backbone_level_at_infinity(m)
        except Exception:
            inf = None
        if inf is not None:
            bars.append(float(inf))
    if not bars:
        return None
    lo = float(pts[i - 1].b) if i > 0 else -math.inf
    hi = float(pts[i + 1].b) if i + 1 < len(pts) else math.inf
    return {"minimum_b": float(pts[i].b), "minimum_level": value(pts[i]),
            "capture_level": min(bars), "between_saddles": [lo, hi]}


def _decided(rec: dict) -> str:
    cap = rec.get("capture")
    if not cap:
        return ""
    if rec.get("walls_end_in_basin"):
        return " both walls reach the basin,"
    if rec.get("first_run_reaches_capture_level"):
        return " first run passes the capture level but a wall ends outside the basin,"
    return " first run stops above the capture level,"


def describe(rec: dict) -> str:
    if not rec.get("cells"):
        return f"  branch {rec['branch']:2d}: {rec.get('note', 'no cells')}"
    frac = rec["longest_run_fraction"]
    widen = rec["widening"]/rec["arclength"] if rec["arclength"] else 0.0
    inside = rec["trace_inside"]
    return (f"  branch {rec['branch']:2d} (saddle b = {rec['saddle_b']:+.4g}, {rec['term']}):"
            f" cells {rec['proved']}/{rec['cells']}"
            f" (fan {rec['fan_cells']}, graph {rec['graph_cells']})"
            f"{' (stopped on time)' if rec['truncated'] else ''},"
            f" runs {len(rec['runs'])}, longest {100*frac:.1f}% of the stretch,"
            f" breaks {len(rec['breaks'])},"
            f"{_decided(rec)}"
            f" max angle {rec['max_eps']}, widening {widen:.1e} of arclength,"
            f" trace inside {'-' if inside is None else f'{100*inside:.0f}%'},"
            f" {rec['tests']} exact tests, {rec['seconds']} s")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("names", nargs="*", help="zoo cases")
    ap.add_argument("--all", action="store_true", help="every zoo case")
    ap.add_argument("--branch", type=int, action="append",
                    help="branch index (repeatable); default every unstable branch")
    ap.add_argument("--list", action="store_true", help="list unstable branches and stop")
    ap.add_argument("--max-cells", type=int, default=200)
    ap.add_argument("--skip", type=int, default=600)
    ap.add_argument("--tail", type=int, default=40)
    ap.add_argument("--gap", type=float, default=0.3,
                    help="seed half-gap, in units of the cell length or of the "
                         "distance to the nearest b-nullcline, whichever is less")
    ap.add_argument("--order", type=int, default=6, help="Gauss order of the carry")
    ap.add_argument("--seconds", type=float, default=140.0, help="budget per branch")
    ap.add_argument("--out", type=Path, help="append one JSON record per branch")
    ap.add_argument("--resume", action="store_true", help="skip branches already in --out")
    args = ap.parse_args(argv)
    names = list(zoo.names()) if args.all else args.names
    if not names:
        ap.error("give zoo case names or --all")
    have = set()
    if args.out and args.resume and args.out.exists():
        for line in args.out.read_text(encoding="utf-8").splitlines():
            if line.strip():
                r = json.loads(line)
                have.add((r["case"], r["branch"]))
    for name in names:
        m, p = portrait_of(name)
        fld = Field(m)
        unstable = [i for i, br in enumerate(p.branches) if br.kind == "unstable"]
        print(f"{name}: degree of A {len(fld.A) - 1}, unstable branches {unstable}", flush=True)
        if args.list:
            continue
        for i in unstable:
            if args.branch and i not in args.branch:
                continue
            if (name, i) in have:
                continue
            br = p.branches[i]
            diag = getattr(br, "diag", None) or {}
            rec = ladder(fld, np.asarray(br.Y, float), skip=args.skip, tail=args.tail,
                         max_cells=args.max_cells, gap=args.gap, order=args.order,
                         seconds=args.seconds)
            if str(getattr(br, "term", "")) == "capture" and rec.get("cells"):
                cap = capture_level(m, p, fld, np.asarray(br.Y, float)[-1])
                rec["capture"] = cap
                first = rec["runs"][0] if rec["runs"] and rec["runs"][0]["first"] == 0 else None
                rec["first_run_reaches_capture_level"] = bool(
                    cap and first and first["bottom_level"] < cap["capture_level"])
                # binary64 reading: both walls end in the minimum's own component
                rec["walls_end_in_basin"] = bool(
                    rec["first_run_reaches_capture_level"] and all(
                        cap["between_saddles"][0] < w[1] < cap["between_saddles"][1]
                        and fld.loss(w) < cap["capture_level"]
                        for w in first["exit"].values()))
            rec.update(case=name, branch=i, term=str(getattr(br, "term", "")),
                       saddle_b=float(diag.get("saddle_b", float("nan"))),
                       direction=diag.get("unstable_direction"),
                       vertices=int(len(br.Y)), degree_A=len(fld.A) - 1)
            print(describe(rec), flush=True)
            if args.out:
                args.out.parent.mkdir(parents=True, exist_ok=True)
                with args.out.open("a", encoding="utf-8") as fh:
                    fh.write(json.dumps(rec) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
