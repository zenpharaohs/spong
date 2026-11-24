"""Qualification gates for the ladder (spong/spong_ladder.h).

The reference below is the Python implementation the fan-ladder script used
before the proposals and the loop moved into the backend.  Its arithmetic is
the backend's: IEEE +, -, *, / and sqrt, one rounding each, lengths as
sqrt(x*x + y*y); the rational construction of the graph chart is in
Fractions.  The backend has to return the same cells and the same record,
bit for bit and, for the carried half-width, as the same rational.

The exact signs the reference asks for come from the fence plan; those are
qualified against Fractions in test_native_fence.py.

A ladder also hands back the pieces it accepted (spong_ladder_piece).  The
second half of this file repeats every exact test behind them in Fractions,
with its own polynomial arithmetic and its own Bernstein sign and no call
into the backend, and checks the joins the header calls exact.
"""

from fractions import Fraction
from math import comb, gcd
import math
import random

import numpy as np
import pytest

from spong import _native
from spong import _poly as P

RIGHT, LEFT = +1, -1
_FAN_EPS = (1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2)
_FAN_SUBSTEPS = (2, 8, 32)
_TAN_TURN, _SPEED, _TURN_DEPTH, _MAX_NODES = 0.10033467208545055, 1.25, 7, 160
_SHRINK = (Fraction(1), Fraction(1, 4), Fraction(1, 16), Fraction(4), Fraction(16), Fraction(64))
_KIND = {"continue": 0, "window": 1, "edge": 2, "fresh": 3}


def _norm(x, y):
    return math.sqrt(x*x + y*y)


def _div(x, y):
    """IEEE division: a zero divisor gives an infinity or a NaN."""
    if y != 0.0:
        return x/y
    if x == 0.0 or x != x:
        return math.nan
    return math.copysign(math.inf, x)*math.copysign(1.0, y)


def _horner(c, x):
    acc = 0.0
    for v in reversed(c):
        acc = acc*x + v
    return acc


def _finite(*xs):
    return all(math.isfinite(x) for x in xs)


def _compose(poly, inner):
    out = [Fraction(0)]
    for c in reversed(poly):
        out = P.add(P.mul(out, inner), [Fraction(c)])
    return out


def _integers(poly):
    den = 1
    for c in poly:
        den = den*c.denominator//gcd(den, c.denominator)
    return [int(c*den) for c in poly], den


def _chart(v0, v1):
    return "b" if abs(v1[1] - v0[1]) >= abs(v1[0] - v0[0]) else "a"


def _point(chart, x, y):
    return (y, x) if chart == "b" else (x, y)


class _Reference:
    def __init__(self, m, order=6):
        self.kernel, self.C, self.order = m._native_kernel, float(m.C), order
        self.plan = _native.FencePlan(*_integers(P.poly(m.alpha)),
                                      *_integers(P.poly(m.beta)))
        self.coefficients = (m._fa, m._fap, m._fapp, m._fb, m._fbp, m._fbpp)

    # ---- the field ------------------------------------------------------ #

    def loss(self, q):
        return self.kernel.loss(q[0], q[1], self.C)

    def descent(self, q):
        ga, gb = self.kernel.gradient(q[0], q[1])
        return (-ga, -gb)

    def outward(self, f, side):
        r = _norm(f[0], f[1])
        return (side*_div(f[1], r), side*_div(-f[0], r))

    def base(self, b):
        return tuple(_horner(c, b) for c in self.coefficients)

    def transverse_scale(self, q, h):
        _, Ap, _, _, Bp, _ = self.base(q[1])
        best = None
        for c in (h, abs(q[0]), abs(q[0] - _div(2.0*Bp, Ap))):
            if math.isfinite(c) and c > 0.0 and (best is None or c < best):
                best = c
        return h if best is None else best

    def slaved_slope(self, q, chart):
        A, Ap, App, B, Bp, Bpp = self.base(q[1])
        if chart == "b":
            return _div(Bp*A - B*Ap, A*A)
        return _div(1.0, _div(2.0*(Bpp*Ap - Bp*App), Ap*Ap))

    # ---- the fan cell --------------------------------------------------- #

    def advance(self, q, target, depth):
        dloss = target - self.loss(q)
        if not dloss < 0.0:
            return []
        qn = tuple(self.kernel.potential_step(q[0], q[1], dloss, self.order))
        if depth == 0 or not _finite(*qn):
            return [qn]
        f0, f1 = self.descent(q), self.descent(qn)
        cross = f0[0]*f1[1] - f0[1]*f1[0]
        dot = f0[0]*f1[0] + f0[1]*f1[1]
        turned = not (dot > 0.0 and abs(cross) <= _TAN_TURN*dot)
        n0, n1 = f0[0]*f0[0] + f0[1]*f0[1], f1[0]*f1[0] + f1[1]*f1[1]
        if not turned and n0 <= _SPEED*n1 and n1 <= _SPEED*n0:
            return [qn]
        first = self.advance(q, self.loss(q) + 0.5*dloss, depth - 1)
        if not first or not _finite(*first[-1]):
            return [qn]
        return first + self.advance(first[-1], target, depth - 1)

    def carry(self, q, level, nsub):
        start = self.loss(q)
        if not _finite(q[0], q[1], start, level):
            return None           # never "already below the level" by a NaN
        if not start > level:
            return [q]
        pts = [q]
        for j in range(nsub):
            dloss = (level - self.loss(q))/(nsub - j)
            if not dloss < 0.0:
                break
            new = self.advance(q, self.loss(q) + dloss, _TURN_DEPTH)
            if not new or not all(_finite(*p) for p in new):
                return None
            pts.extend(new)
            if len(pts) > _MAX_NODES:
                return None
            q = new[-1]
        return pts

    def wall(self, pts, side, eps):
        length, nodes = 0.0, [pts[0]]
        for j in range(1, len(pts)):
            length += _norm(pts[j][0] - pts[j - 1][0], pts[j][1] - pts[j - 1][1])
            n = self.outward(self.descent(pts[j]), side)
            push = eps*length
            nodes.append((pts[j][0] + push*n[0], pts[j][1] + push*n[1]))
        tangents = []
        for q in nodes:
            f = self.descent(q)
            n, r = self.outward(f, side), _norm(f[0], f[1])
            tangents.append((_div(f[0], r) + eps*n[0], _div(f[1], r) + eps*n[1]))
        arcs = []
        for j in range(len(nodes) - 1):
            chord = _norm(nodes[j + 1][0] - nodes[j][0], nodes[j + 1][1] - nodes[j][1])
            if chord == 0.0:
                return None, nodes
            arcs.append((nodes[j], (chord*tangents[j][0], chord*tangents[j][1]),
                         nodes[j + 1], (chord*tangents[j + 1][0], chord*tangents[j + 1][1])))
        return arcs, nodes

    def fan_cell(self, right, left, level):
        """(outcome, substeps, eps, right end, left end, grown, tests)."""
        starts, paths, tests = ((RIGHT, right), (LEFT, left)), {}, 0
        for tier in (_FAN_EPS[:3], _FAN_EPS[3:]):
            for nsub in _FAN_SUBSTEPS:
                if nsub not in paths:
                    got = [self.carry(q, level, nsub) for _, q in starts]
                    paths[nsub] = got if all(p is not None for p in got) else None
                if paths[nsub] is None:
                    continue
                for eps in tier:
                    ends, grown, ok = [], 0.0, True
                    for (side, _), pts in zip(starts, paths[nsub]):
                        arcs, nodes = self.wall(pts, side, eps)
                        if arcs is None:
                            ok = False
                            break
                        for p0, m0, p1, m1 in arcs:
                            tests += 2
                            if not _finite(*p0, *m0, *p1, *m1):
                                ok = False
                                break
                            cross, dot = self.plan.hermite(p0[0], p0[1], m0[0], m0[1],
                                                           p1[0], p1[1], m1[0], m1[1])
                            if cross != side or dot != 1:
                                ok = False
                                break
                        if not ok:
                            break
                        ends.append(nodes[-1])
                        grown += _norm(nodes[-1][0] - pts[-1][0], nodes[-1][1] - pts[-1][1])
                    if ok:
                        return (0, nsub, eps, ends[0], ends[1], grown, tests)
        outcome = 2 if any(p is not None for p in paths.values()) else 1
        return (outcome, 0, 0.0, (0.0, 0.0), (0.0, 0.0), 0.0, tests)

    # ---- the graph chart ------------------------------------------------ #

    def arc_cross(self, pa, pb):
        return self.plan.arc(pa or (0,), pb or (0,), (("cross",),))[0]

    def graph_cell(self, v0, v1, chart, entry, counter):
        """None, or the cell: exact e_in and e_out, the exit points.  Data
        that is not finite makes no cell (the ladder goes on to a break;
        called directly, the backend refuses it)."""
        read = [*v0, *v1]
        if entry[0] in ("window", "edge"):
            read += [x for q in entry[1] for x in q]
        elif entry[0] == "fresh":
            read.append(entry[1])
        if not _finite(*read):
            return None
        xi = 1 if chart == "b" else 0
        x0, x1 = Fraction(v0[xi]), Fraction(v1[xi])
        y0, y1 = Fraction(v0[1 - xi]), Fraction(v1[1 - xi])
        if x0 == x1:
            return None
        dx = x1 - x0
        sigma = 1 if dx > 0 else -1
        floor = Fraction(64*max(math.ulp(abs(v0[1 - xi])), math.ulp(abs(v1[1 - xi]))))
        forward = sigma if chart == "b" else -sigma
        proposals = []
        for kind in ("field", "slaved"):
            ms = []
            for v in (v0, v1):
                if kind == "field":
                    F = self.descent(v)
                    fx, fy = (F[1], F[0]) if chart == "b" else (F[0], F[1])
                    ms.append(fy/fx if fx != 0.0 else math.nan)
                else:
                    ms.append(self.slaved_slope(v, chart))
            if _finite(*ms):
                proposals.append((Fraction(ms[0]), Fraction(ms[1])))
        for m0, m1 in proposals:
            h = [y0, m0*dx, -3*y0 - 2*m0*dx + 3*y1 - m1*dx, 2*y0 + m0*dx - 2*y1 + m1*dx]
            t_in = Fraction(0)
            if entry[0] == "continue":
                e_ins = [entry[1]]
            elif entry[0] in ("window", "edge"):
                need, ts = Fraction(0), []
                for q in entry[1]:
                    t = (Fraction(q[xi]) - x0)/dx
                    ts.append(t)
                    need = max(need, abs(Fraction(q[1 - xi]) - P.eval_at(h, t)))
                if entry[0] == "edge":
                    t_in = min(ts)
                    if t_in < Fraction(-1, 2) or not max(ts) < 1:
                        continue
                else:
                    t_in = min(Fraction(0), min(ts))
                    if t_in < Fraction(-1, 2):
                        continue
                    if t_in < 0:
                        t_in *= Fraction(9, 8)
                e_ins = [max(floor, need*c) for c in (Fraction(9, 8), 2, 8, 32)]
            else:
                e_ins = [max(floor, Fraction(entry[1])*c)
                         for c in (Fraction(3, 10), Fraction(3, 100), Fraction(3, 1000),
                                   Fraction(3, 10**5), Fraction(3, 10**8), Fraction(3, 10**11))]
            hs = _compose(h, [t_in, 1 - t_in])
            xs = [x0 + t_in*dx, (1 - t_in)*dx]
            for e_in in e_ins:
                for ratio in _SHRINK:
                    e_out = max(floor, e_in*ratio)
                    es = [e_in, e_out - e_in]
                    ok = True
                    for sign in (+1, -1):
                        ys = P.add(hs, P.scale(es, Fraction(sign)))
                        counter[0] += 1
                        if self.arc_cross(*_point(chart, xs, ys)) != sign*forward:
                            ok = False
                            break
                    if not ok:
                        continue
                    for s_end in (Fraction(0), Fraction(1)):
                        xe = xs[0] + s_end*xs[1]
                        ymid, half = P.eval_at(hs, s_end), es[0] + s_end*es[1]
                        counter[0] += 1
                        if self.arc_cross(*_point(chart, [xe], [ymid - half, 2*half])) != forward:
                            ok = False
                            break
                    if not ok:
                        continue
                    if entry[0] == "edge":
                        (xa, ya), (xb, yb) = ((Fraction(q[xi]), Fraction(q[1 - xi]))
                                              for q in entry[1])
                        tp = [(xa - x0)/dx, (xb - xa)/dx]
                        off = P.sub([ya, yb - ya], _compose(h, tp))
                        wid = _compose([e_in - (e_out - e_in)*t_in/(1 - t_in),
                                        (e_out - e_in)/(1 - t_in)], tp)
                        counter[0] += 2
                        if not (_native.polynomial_sign_unit(P.sub(wid, off)) == 1
                                and _native.polynomial_sign_unit(P.add(wid, off)) == 1):
                            continue
                    y_out = P.eval_at(hs, Fraction(1))
                    up = tuple(float(c) for c in _point(chart, x1, y_out + e_out))
                    lo = tuple(float(c) for c in _point(chart, x1, y_out - e_out))
                    return {"e_out": e_out, "e_in": e_in, "upper": up, "lower": lo,
                            "extended": t_in != 0}
        return None

    def graph_span(self, Y, i0, i1, entry, counter, depth=0):
        v0, v1 = Y[i0], Y[i1]
        chart = _chart(v0, v1)
        e = entry
        if entry[0] == "state":
            e = (("continue", entry[2]) if entry[1] == chart
                 else ("window", [entry[3], entry[4]]))
        cell = self.graph_cell(v0, v1, chart, e, counter)
        if cell is not None:
            return chart, cell
        if i1 - i0 < 2 or depth >= 8:
            return None
        mid = (i0 + i1)//2
        left = self.graph_span(Y, i0, mid, entry, counter, depth + 1)
        if left is None:
            return None
        lc, lcell = left
        state = ("state", lc, lcell["e_out"], lcell["upper"], lcell["lower"])
        right = self.graph_span(Y, mid, i1, state, counter, depth + 1)
        if right is None:
            return None
        right[1]["e_in"] = lcell["e_in"]
        return right

    def sides(self, upper, lower):
        F = self.descent((0.5*(upper[0] + lower[0]), 0.5*(upper[1] + lower[1])))
        d = (upper[0] - lower[0], upper[1] - lower[1])
        if F[0]*d[1] - F[1]*d[0] < 0.0:
            return {RIGHT: upper, LEFT: lower}
        return {RIGHT: lower, LEFT: upper}

    # ---- the ladder ----------------------------------------------------- #

    def ladder(self, Y, skip, tail, max_cells, gap, walls=None):
        n = len(Y) - skip - tail
        if n < 8:
            return {"cells": 0, "note": "branch too short"}
        stride = max(1, -(-n // max_cells))
        picks = list(range(skip, len(Y) - tail, stride))
        V, idx, levels = [Y[picks[0]]], [picks[0]], [self.loss(Y[picks[0]])]
        for i in picks[1:]:
            c = self.loss(Y[i])
            if c < levels[-1] - 1e-13*(1.0 + abs(levels[-1])):
                V.append(Y[i])
                idx.append(i)
                levels.append(c)
        K = len(V)
        arclength = 0.0
        for k in range(K - 1):
            arclength += _norm(V[k + 1][0] - V[k][0], V[k + 1][1] - V[k][1])
        tests = [0]
        W = None if walls is None else {RIGHT: walls[0], LEFT: walls[1]}
        linked = edge = walls is not None
        first_cell, G = None, None
        run, runs, breaks = None, [], []
        eps_hist = {e: 0 for e in _FAN_EPS}
        proved = stiff = inside = seen = fan_cells = graph_cells = handoffs = 0
        gapw = lambda w: _norm(w[RIGHT][0] - w[LEFT][0], w[RIGHT][1] - w[LEFT][1])  # noqa: E731

        def close(gap_now):
            nonlocal run
            if run and run["cells"]:
                run["exit_gap"] = gap_now
                runs.append(run)
            run = None

        def took(cell):
            nonlocal fan_cells
            _, _, eps, right, left, grown, _ = cell
            fan_cells += 1
            run["fan"] += 1
            eps_hist[eps] += 1
            run["max_eps"] = max(run["max_eps"], eps)
            run["widening"] += grown
            return {RIGHT: right, LEFT: left}

        for k in range(K - 1):
            v0, v1 = V[k], V[k + 1]
            h = _norm(v1[0] - v0[0], v1[1] - v0[1])
            chart = _chart(v0, v1)
            if run is None:
                run = {"first": k, "cells": 0, "fan": 0, "graph": 0, "max_eps": 0.0,
                       "widening": 0.0, "length": 0.0, "entry_gap": None,
                       "top_level": levels[k]}
            fan, why = None, "carry"
            if G is None and W is None:
                F = self.descent(v0)
                d0 = gap*self.transverse_scale(v0, h)
                seed = {}
                for s in (RIGHT, LEFT):
                    nrm = self.outward(F, s)
                    seed[s] = (v0[0] + d0*nrm[0], v0[1] + d0*nrm[1])
                if _finite(*seed[RIGHT], *seed[LEFT]):
                    W = seed            # no seed where the field vanishes
            if G is None and W is not None:
                gap_in = gapw(W)
                if run["entry_gap"] is None:
                    run["entry_gap"] = gap_in
                cell = self.fan_cell(W[RIGHT], W[LEFT], levels[k + 1])
                tests[0] += cell[6]
                if cell[0] == 0:
                    fan = cell
                else:
                    why = "carry" if cell[0] == 1 else "test"
            if fan is not None:
                W = took(fan)
                if gapw(W) < 0.5*gap_in:
                    stiff += 1
                exits = W
            else:
                if G is not None:
                    entry = ("state",) + G
                elif edge and W is not None:
                    entry = ("edge", [W[RIGHT], W[LEFT]])
                elif linked and W is not None:
                    entry = ("window", [W[RIGHT], W[LEFT]])
                else:
                    entry = ("fresh", self.transverse_scale(v0, h))
                cell = None
                if entry[0] == "window" and k >= 1:
                    wide = _chart(V[k - 1], v1)
                    cell = self.graph_cell(V[k - 1], v1, wide, entry, tests)
                    if cell is not None:
                        chart = wide
                if cell is None:
                    span = self.graph_span(Y, idx[k], idx[k + 1], entry, tests)
                    if span is not None:
                        chart, cell = span
                if cell is None and G is not None:
                    Wg = self.sides(G[2], G[3])
                    back = self.fan_cell(Wg[RIGHT], Wg[LEFT], levels[k + 1])
                    tests[0] += back[6]
                    if back[0] == 0:
                        fan = back
                        W = took(fan)
                        G = None
                        handoffs += 1
                        exits = W
                if cell is None and fan is None:
                    breaks.append({"cell": k, "reason": why if G is None else "graph",
                                   "chart": chart, "a": v0[0], "b": v0[1]})
                    close(gapw(W) if W is not None
                          else (float(2*G[1]) if G is not None else 0.0))
                    W, G, linked, edge = None, None, False, False
                    continue
                if cell is not None:
                    if entry[0] == "window" or (entry[0] == "state" and entry[1] != chart):
                        handoffs += 1
                    if run["entry_gap"] is None:
                        run["entry_gap"] = float(2*cell["e_in"])
                    G = (chart, cell["e_out"], cell["upper"], cell["lower"])
                    W = None
                    graph_cells += 1
                    run["graph"] += 1
                    exits = self.sides(cell["upper"], cell["lower"])
            proved += 1
            if edge:
                first_cell = "fan" if fan is not None else "graph"
            linked, edge = True, False
            run["cells"] += 1
            run["last"] = k
            run["length"] += h
            run["bottom_level"] = levels[k + 1]
            run["exit"] = {"right": list(exits[RIGHT]), "left": list(exits[LEFT])}
            F = self.descent(v1)
            seen += 1
            el, er = exits[LEFT], exits[RIGHT]
            if (F[0]*(v1[1] - el[1]) - F[1]*(v1[0] - el[0]) <= 0.0
                    and F[0]*(er[1] - v1[1]) - F[1]*(er[0] - v1[0]) <= 0.0):
                inside += 1
        if run and run["cells"]:
            ex = run["exit"]
            close(_norm(ex["right"][0] - ex["left"][0], ex["right"][1] - ex["left"][1]))
        widening, longest = 0.0, 0.0
        for r in runs:
            widening += r["widening"]
            longest = max(longest, r["length"])
        return {
            "top_level": levels[0], "bottom_level": levels[-1],
            "cells": K - 1, "proved": proved, "fan_cells": fan_cells,
            "graph_cells": graph_cells, "handoffs": handoffs,
            "runs": runs, "breaks": breaks, "collapse_cells": stiff,
            "eps_hist": {repr(e): c for e, c in eps_hist.items() if c},
            "max_eps": max((r["max_eps"] for r in runs), default=None),
            "widening": widening, "arclength": arclength,
            "longest_run_fraction": (longest/arclength if arclength else None),
            "trace_inside": (inside/seen if seen else None),
            "tests": tests[0], "first_cell": first_cell,
        }


# ----------------------------------------------------------------- traces --- #

def _trace(ref, q, steps, fraction):
    """An orbit from q by the backend's potential-rate stepper: each step
    drops the loss by `fraction` of |F|^2 at its start."""
    out = [q]
    for _ in range(steps):
        f = ref.descent(q)
        g2 = f[0]*f[0] + f[1]*f[1]
        if not g2 > 1e-18:
            break
        q = tuple(ref.kernel.potential_step(q[0], q[1], -fraction*g2, 6))
        if not _finite(*q):
            break
        out.append(q)
    return out


def _starts(ref, rng, count):
    out = []
    while len(out) < count:
        q = (rng.uniform(-2.0, 2.0), rng.uniform(-2.0, 3.0))
        f = ref.descent(q)
        if f[0]*f[0] + f[1]*f[1] > 1e-4:
            out.append(q)
    return out


def _run_ladder(ref, Y, skip, tail, max_cells, gap, walls=None, batch=1):
    lad = ref.plan.ladder(ref.kernel, ref.C, np.array(Y, dtype=float), skip, tail,
                          max_cells, gap, ref.order, walls)
    while not lad.advance(batch):
        assert not lad.done
    assert lad.done
    return lad


def _native_ladder(ref, Y, skip, tail, max_cells, gap, walls=None, batch=1):
    return _run_ladder(ref, Y, skip, tail, max_cells, gap, walls, batch).record()


_SETTINGS = ((0, 0, 40, 0.3), (5, 3, 12, 0.3), (0, 0, 25, 30.0), (2, 0, 60, 1e-3),
             (0, 4, 7, 3.0), (0, 0, 25, 30.0))


def _ladder_cases(ref):
    """Ladders along orbits: seeded narrow and far too wide, coarse and
    fine, with and without wall vertices handed in.  Yields (start, setting,
    trace, skip, tail, max_cells, gap, walls)."""
    rng = random.Random(23)
    for i, q in enumerate(_starts(ref, rng, 8)):
        Y = _trace(ref, q, 300, rng.choice((0.01, 0.05)))
        for j, (skip, tail, max_cells, gap) in enumerate(_SETTINGS):
            walls = None
            if j % 2 == 0 and len(Y) > skip:
                v = Y[skip]
                n = ref.outward(ref.descent(v), RIGHT)
                d = rng.choice((1e-7, 1e-3, 0.2))
                walls = ((v[0] + d*n[0], v[1] + d*n[1]), (v[0] - d*n[0], v[1] - d*n[1]))
            yield i, j, Y, skip, tail, max_cells, gap, walls


# ------------------------------------------------------------------ tests --- #

def test_fan_cell_matches_reference(d2):
    """Windows across orbits of a model, narrow to far too wide, shallow to
    deep cells: the backend's cell is the reference's, bit for bit."""
    m, _ = d2
    ref = _Reference(m)
    rng = random.Random(5)
    outcomes = {0: 0, 1: 0, 2: 0}
    for made, q in enumerate(_starts(ref, rng, 120)):
        f = ref.descent(q)
        n = ref.outward(f, RIGHT)
        gap = rng.choice((1e-6, 1e-4, 1e-2, 0.3, 2.0))
        right = (q[0] + gap*n[0], q[1] + gap*n[1])
        left = (q[0] - gap*n[0], q[1] - gap*n[1])
        # mostly a modest drop; sometimes a level far below anything the
        # model has, which the stepper cannot reach
        drop = (rng.choice((1e-4, 1e-2, 0.3, 3.0))*(f[0]*f[0] + f[1]*f[1])
                if made % 10 else 1e9)
        level = ref.loss(q) - drop
        want = ref.fan_cell(right, left, level)
        got = ref.plan.fan_cell(ref.kernel, ref.C, right[0], right[1],
                                left[0], left[1], level)
        assert got == want, (right, left, level)
        outcomes[want[0]] += 1
    assert outcomes[0] > 20 and outcomes[2] > 0, outcomes
    with pytest.raises(TypeError):
        ref.plan.fan_cell(object(), 0.0, 0.0, 0.0, 0.0, 0.0, 0.0)
    with pytest.raises(ValueError):
        ref.plan.fan_cell(ref.kernel, ref.C, 0.0, 1.0, 0.1, 1.0, 0.0, 5)


def test_fan_cell_proves_nothing_from_what_is_not_a_number(d2):
    """A wall vertex or a level that is not finite compares as "not above
    the level"; that must not pass for a wall with nothing left to prove."""
    m, _ = d2
    ref = _Reference(m)
    q = (0.7, 0.4)
    level = ref.loss(q) - 1e-3
    for right, left, lv in (((math.nan, 0.4), q, level), (q, (0.7, math.inf), level),
                            (q, q, math.nan), ((math.nan, math.nan),)*2 + (level,)):
        got = ref.plan.fan_cell(ref.kernel, ref.C, right[0], right[1],
                                left[0], left[1], lv)
        assert got[0] == 1 and got[6] == 0, got
        assert got == ref.fan_cell(right, left, lv)
    # a finite vertex already below the level has no arc in the cell
    got = ref.plan.fan_cell(ref.kernel, ref.C, q[0], q[1], q[0], q[1], ref.loss(q) + 1.0)
    assert got[0] == 0 and got[6] == 0 and got[3] == q and got[4] == q


def _native_graph(ref, v0, v1, chart, entry):
    kind = _KIND[entry[0]]
    points = scale = width = None
    if kind == 0:
        width = entry[1]
    elif kind in (1, 2):
        points = tuple(tuple(q) for q in entry[1])
    else:
        scale = entry[1]
    return ref.plan.graph_cell(ref.kernel, ref.C, v0[0], v0[1], v1[0], v1[1],
                               1 if chart == "b" else 0, kind, points,
                               0.0 if scale is None else scale, width)


def _graph_want(cell, tests):
    if cell is None:
        return (False, tests)
    return (True, tests, cell["upper"], cell["lower"], float(2*cell["e_in"]),
            float(2*cell["e_out"]), cell["extended"],
            (cell["e_out"].numerator, cell["e_out"].denominator))


def test_graph_cell_matches_reference(d2):
    """Graph cells along orbits, entered every way: the backend's cell is
    the reference's, the exit points bit for bit and the carried half-width
    as the same rational."""
    m, _ = d2
    ref = _Reference(m)
    rng = random.Random(11)
    seen = {k: [0, 0] for k in _KIND}
    charts = set()
    for q in _starts(ref, rng, 14):
        Y = _trace(ref, q, 40, rng.choice((0.01, 0.03, 0.1)))
        carried = None                       # (chart, exact half-width)
        for k in range(len(Y) - 1):
            v0, v1 = Y[k], Y[k + 1]
            chart = _chart(v0, v1)
            h = _norm(v1[0] - v0[0], v1[1] - v0[1])
            n = ref.outward(ref.descent(v0), RIGHT)
            d = rng.choice((1e-9, 1e-6, 1e-3, 0.05))*h
            pair = [(v0[0] + d*n[0], v0[1] + d*n[1]), (v0[0] - d*n[0], v0[1] - d*n[1])]
            entries = [("fresh", h), ("fresh", ref.transverse_scale(v0, h)),
                       ("window", pair), ("edge", pair)]
            if carried is not None and carried[0] == chart:
                entries.append(("continue", carried[1]))
            carried = None
            for entry in entries:
                counter = [0]
                cell = ref.graph_cell(v0, v1, chart, entry, counter)
                got = _native_graph(ref, v0, v1, chart, entry)
                assert got == _graph_want(cell, counter[0]), (v0, v1, chart, entry)
                seen[entry[0]][cell is not None] += 1
                if cell is not None:
                    carried = (chart, cell["e_out"])
                    charts.add(chart)
    assert charts == {"a", "b"}, charts
    for kind, (failed, passed) in seen.items():
        assert passed > 0, (kind, seen)
    assert sum(failed for failed, _ in seen.values()) > 0, seen


def test_graph_cell_degenerate_and_refused(d2):
    m, _ = d2
    ref = _Reference(m)
    v0, v1 = (0.7, 0.4), (0.69, 0.41)
    # no extent in the chart's abscissa: not a cell, and no test asked
    assert ref.plan.graph_cell(ref.kernel, ref.C, 0.7, 0.4, 0.8, 0.4, 1, 3, None, 0.1) == (False, 0)
    assert ref.graph_cell((0.7, 0.4), (0.8, 0.4), "b", ("fresh", 0.1), [0]) is None
    with pytest.raises(ValueError):          # nothing to continue
        ref.plan.graph_cell(ref.kernel, ref.C, *v0, *v1, 1, 0)
    with pytest.raises(ValueError):          # a width that is not positive
        ref.plan.graph_cell(ref.kernel, ref.C, *v0, *v1, 1, 0, None, 0.0, Fraction(0))
    with pytest.raises(ValueError):          # a window without its points
        ref.plan.graph_cell(ref.kernel, ref.C, *v0, *v1, 1, 1)
    with pytest.raises(ValueError):          # a point that is not a number
        ref.plan.graph_cell(ref.kernel, ref.C, *v0, *v1, 1, 1,
                            ((math.nan, 0.4), (0.7, 0.4)))
    with pytest.raises(ValueError):          # a chart that does not exist
        ref.plan.graph_cell(ref.kernel, ref.C, *v0, *v1, 2, 3, None, 0.1)


def test_ladder_matches_reference(d2):
    """Whole ladders along orbits: seeded narrow and far too wide, coarse
    and fine, with and without wall vertices handed in.  The backend's
    record is the reference's in every entry."""
    m, _ = d2
    ref = _Reference(m)
    total = {"proved": 0, "fan_cells": 0, "graph_cells": 0, "handoffs": 0,
             "breaks": 0, "runs": 0, "collapse_cells": 0}
    reasons, firsts = set(), set()
    for i, j, Y, skip, tail, max_cells, gap, walls in _ladder_cases(ref):
        want = ref.ladder(Y, skip, tail, max_cells, gap, walls)
        got = _native_ladder(ref, Y, skip, tail, max_cells, gap, walls,
                             batch=1 + j)
        assert got == want, (i, skip, tail, max_cells, gap, walls)
        if "note" in want:
            continue
        for key in total:
            total[key] += len(want[key]) if key in ("breaks", "runs") else want[key]
        reasons.update(b["reason"] for b in want["breaks"])
        firsts.add(want["first_cell"])
        assert want["proved"] == want["fan_cells"] + want["graph_cells"]
        assert want["proved"] + len(want["breaks"]) == want["cells"]
    assert all(total[key] > 0 for key in ("proved", "fan_cells", "graph_cells",
                                          "handoffs", "breaks", "runs")), total
    assert len(reasons) >= 2, reasons
    assert {"fan", "graph"} & firsts, firsts


def test_ladder_edges(d2):
    m, _ = d2
    ref = _Reference(m)
    Y = _trace(ref, (0.7, 0.4), 60, 0.05)
    assert len(Y) > 30
    trace = np.array(Y, dtype=float)
    # a stretch too short to ladder
    lad = ref.plan.ladder(ref.kernel, ref.C, trace, len(Y) - 5, 0, 10, 0.3)
    assert lad.done and lad.advance(3) is True
    assert lad.record() == {"cells": 0, "note": "branch too short"}
    assert ref.ladder(Y, len(Y) - 5, 0, 10, 0.3) == lad.record()
    # the record of a ladder stopped part way is the record so far
    lad = ref.plan.ladder(ref.kernel, ref.C, trace, 0, 0, 30, 0.3)
    assert not lad.done
    assert lad.advance(4) is False
    part = lad.record()
    assert part["cells"] == 4 and part["proved"] + len(part["breaks"]) == 4
    assert all("exit_gap" in r for r in part["runs"])
    while not lad.advance(5):
        pass
    assert lad.record() == ref.ladder(Y, 0, 0, 30, 0.3)
    # wall vertices that are not numbers prove nothing
    nan = (math.nan, math.nan)
    got = _native_ladder(ref, Y, 0, 0, 30, 0.3, (nan, nan))
    assert got == ref.ladder(Y, 0, 0, 30, 0.3, (nan, nan))
    assert got["first_cell"] is None and got["breaks"][0]["cell"] == 0
    assert "nan" not in repr(got)
    with pytest.raises(ValueError):
        ref.plan.ladder(ref.kernel, ref.C, trace, 0, 0, 0, 0.3)       # no cells asked
    with pytest.raises(ValueError):
        ref.plan.ladder(ref.kernel, ref.C, trace, 0, 0, 10, 0.3, 5)   # no such order
    with pytest.raises(ValueError):
        ref.plan.ladder(ref.kernel, ref.C, trace[:, :1].copy(), 0, 0, 10, 0.3)
    with pytest.raises(TypeError):
        ref.plan.ladder(object(), ref.C, trace, 0, 0, 10, 0.3)


# ------------------------------------------------- the pieces, repeated --- #

def _padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def _pscale(p, c):
    return [c*x for x in p]


def _pmul(p, q):
    out = [Fraction(0)]*(len(p) + len(q) - 1) if p and q else []
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i + j] += x*y
    return out


def _pderiv(p):
    return [k*p[k] for k in range(1, len(p))]


def _pcompose(p, inner):
    out = []
    for c in reversed(p):
        out = _padd(_pmul(out, inner), [c])
    return out


def _peval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc*x + c
    return acc


def _sign01(c, depth=10):
    """+1 or -1 when the Bernstein coefficients of c on [0, 1], or of its
    halves down to the given depth, all have that strict sign; else 0."""
    c = list(c)
    while c and c[-1] == 0:
        c.pop()
    if not c:
        return 0
    n = len(c) - 1
    b = [sum(Fraction(comb(j, i), comb(n, i))*c[i] for i in range(j + 1))
         for j in range(n + 1)]

    def walk(b, depth):
        if all(x > 0 for x in b):
            return 1
        if all(x < 0 for x in b):
            return -1
        if depth == 0 or b[0]*b[-1] <= 0:
            return 0
        rows = [b]
        while len(rows[-1]) > 1:
            r = rows[-1]
            rows.append([(r[i] + r[i + 1])/2 for i in range(len(r) - 1)])
        s = walk([r[0] for r in rows], depth - 1)
        return s if s != 0 and walk([r[-1] for r in reversed(rows)], depth - 1) == s else 0

    return walk(b, depth)


class _Recheck:
    """Every exact test behind a ladder's pieces, from the model's A and B
    and the pieces alone."""

    def __init__(self, m):
        self.A = [Fraction(c) for c in P.poly(m.alpha)]
        self.B = [Fraction(c) for c in P.poly(m.beta)]
        self.Ap, self.Bp = _pderiv(self.A), _pderiv(self.B)
        self.tests = 0

    def field(self, a, b):
        """F = -grad L along the curve (a(s), b(s)); L = C - 2 a B(b) + a^2 A(b)."""
        fa = _padd(_pscale(_pcompose(self.B, b), 2),
                   _pscale(_pmul(a, _pcompose(self.A, b)), -2))
        fb = _padd(_pscale(_pmul(a, _pcompose(self.Bp, b)), 2),
                   _pscale(_pmul(_pmul(a, a), _pcompose(self.Ap, b)), -1))
        return fa, fb

    def cross(self, a, b):
        fa, fb = self.field(a, b)
        self.tests += 1
        return _sign01(_padd(_pmul(_pderiv(a), fb), _pscale(_pmul(_pderiv(b), fa), -1)))

    def dot(self, a, b):
        fa, fb = self.field(a, b)
        self.tests += 1
        return _sign01(_padd(_pmul(_pderiv(a), fa), _pmul(_pderiv(b), fb)))

    @staticmethod
    def hermite(p0, m0, p1, m1):
        p0, m0, p1, m1 = (Fraction(x) for x in (p0, m0, p1, m1))
        return [p0, m0, 3*(p1 - p0) - 2*m0 - m1, 2*(p0 - p1) + m0 + m1]

    def fan(self, q):
        for side, wall, start, end in ((RIGHT, q["right"], q["start"][0], q["end"][0]),
                                       (LEFT, q["left"], q["start"][1], q["end"][1])):
            at = start
            for arc in wall:
                assert (arc[0], arc[1]) == at            # arcs share their end points
                a = self.hermite(arc[0], arc[2], arc[4], arc[6])
                b = self.hermite(arc[1], arc[3], arc[5], arc[7])
                assert self.cross(a, b) == side
                assert self.dot(a, b) == 1
                at = (arc[4], arc[5])
            assert at == end

    def graph(self, q):
        xi = 1 if q["chart"] == "b" else 0
        x0, x1 = Fraction(q["v0"][xi]), Fraction(q["v1"][xi])
        y0, y1 = Fraction(q["v0"][1 - xi]), Fraction(q["v1"][1 - xi])
        dx = x1 - x0
        t_in, e_in, e_out = (Fraction(*q[k]) for k in ("t_in", "e_in", "e_out"))
        assert all(gcd(*q[k]) == 1 and q[k][1] > 0 for k in ("t_in", "e_in", "e_out"))
        assert dx != 0 and e_in > 0 and e_out > 0 and Fraction(-9, 16) <= t_in <= 0
        assert q["extended"] == (t_in != 0)
        u, v = Fraction(q["slope"][0])*dx, Fraction(q["slope"][1])*dx
        h = [y0, u, 3*(y1 - y0) - 2*u - v, 2*(y0 - y1) + u + v]
        rest = 1 - t_in
        hs = _pcompose(h, [t_in, rest])                  # t = t_in + (1 - t_in) s
        xs = [x0 + t_in*dx, rest*dx]
        es = [e_in, e_out - e_in]
        sigma = 1 if dx > 0 else -1
        rung_sign = sigma if xi == 1 else -sigma
        arc = (lambda x, y: (y, x)) if xi == 1 else (lambda x, y: (x, y))
        for sign in (+1, -1):                            # the fences y = h + e, y = h - e
            assert self.cross(*arc(xs, _padd(hs, _pscale(es, sign)))) == sign*rung_sign
        for s in (Fraction(0), Fraction(1)):             # the rungs, from y - e up to y + e
            yc, half = _peval(hs, s), _peval(es, s)
            assert self.cross(*arc([_peval(xs, s)], [yc - half, 2*half])) == rung_sign
        if q["entry"] == "edge":                         # the edge strictly between the fences
            p0, p1 = q["points"]
            px = [Fraction(p0[xi]), Fraction(p1[xi]) - Fraction(p0[xi])]
            py = [Fraction(p0[1 - xi]), Fraction(p1[1 - xi]) - Fraction(p0[1 - xi])]
            t = [(px[0] - x0)/dx, px[1]/dx]              # t along the edge
            off = _padd(py, _pscale(_pcompose(h, t), -1))    # y - h
            slope = (e_out - e_in)/rest
            wid = [e_in + slope*(t[0] - t_in), slope*t[1]]
            self.tests += 2
            assert _sign01(_padd(wid, _pscale(off, -1))) == 1
            assert _sign01(_padd(wid, off)) == 1
        assert _peval(hs, Fraction(1)) == y1
        up, lo = [0.0, 0.0], [0.0, 0.0]
        up[xi] = lo[xi] = q["v1"][xi]
        up[1 - xi], lo[1 - xi] = float(y1 + e_out), float(y1 - e_out)
        assert tuple(up) == q["upper"] and tuple(lo) == q["lower"]   # nearest doubles

    def pieces(self, pieces, walls=None):
        """Every piece, and what ties it to the piece before it."""
        prev = None
        for q in pieces:
            if prev is not None:
                assert q["cell"] >= prev["cell"]
                if q["kind"] == "fan" or prev["kind"] == "fan":
                    assert q["cell"] > prev["cell"]      # a fan piece is a whole cell
            origin = q["origin"]
            if q["kind"] == "fan":
                self.fan(q)
                if origin == "walls":
                    assert q["start"] == tuple(walls)
                elif origin == "fan":
                    assert prev["kind"] == "fan" and q["start"] == prev["end"]
                elif origin == "graph":
                    assert prev["kind"] == "graph"
                    assert set(q["start"]) == {prev["upper"], prev["lower"]}
                else:
                    assert origin == "seed"
            else:
                assert q["kind"] == "graph"
                self.graph(q)
                entry = q["entry"]
                if entry == "continue":
                    assert origin == "graph" and prev["kind"] == "graph"
                    assert q["chart"] == prev["chart"] and q["v0"] == prev["v1"]
                    assert q["e_in"] == prev["e_out"] and q["t_in"] == (0, 1)
                elif entry == "window" and origin == "graph":
                    assert prev["kind"] == "graph" and q["chart"] != prev["chart"]
                    assert q["points"] == (prev["upper"], prev["lower"])
                elif entry == "window":
                    assert origin == "fan" and prev["kind"] == "fan"
                    assert q["points"] == prev["end"]
                elif entry == "edge":
                    assert origin == "walls" and q["points"] == tuple(walls)
                else:
                    assert entry == "fresh" and origin == "seed" and q["points"] is None
            prev = q


def _box_level(check, pt):
    a, b = Fraction(pt[0]), Fraction(pt[1])
    return a*a*_peval(check.A, b) - 2*a*_peval(check.B, b)


def _box_component(check, which, I, J):
    """Strict sign on the box I x J of F_a (which 0) or F_b (which 1), else 0:
    F_a = 2 (B - a A) and F_b = a (2 B' - a A') at both ends of I, for all b of J."""
    if which == 1 and I[0] <= 0 <= I[1]:
        return 0
    signs = []
    for a in I:
        p = (_padd(check.B, _pscale(check.A, -a)) if which == 0
             else _padd(_pscale(check.Bp, 2), _pscale(check.Ap, -a)))
        check.tests += 1
        signs.append(_sign01(_pcompose(p, [J[0], J[1] - J[0]])))
    if signs[0] == 0 or signs[0] != signs[1]:
        return 0
    return signs[0] if which == 0 else signs[0]*(1 if I[0] > 0 else -1)


def _recheck_box(check, q, prev):
    """The box of a fan piece (spong_fence_plan_box) and its tie to the piece
    before, in Fractions."""
    box = q["box"]
    I = (Fraction(box["lo"][0]), Fraction(box["hi"][0]))
    J = (Fraction(box["lo"][1]), Fraction(box["hi"][1]))
    travel = 1 if box["lateral"] == "a" else 0
    assert box["sign"] in (1, -1)
    assert _box_component(check, travel, I, J) == box["sign"]
    assert _box_component(check, 1 - travel, I, J) == box["other"]
    tops = [_box_level(check, p) for p in q["start"]]
    bots = [_box_level(check, p) for p in q["end"]]
    c0 = min(tops) if box["tie"] == "start" else max(tops)
    c1 = max(bots)
    assert c1 < c0
    for c, want in ((c0, 1), (c1, -1)):
        at_lo = (box["sign"] > 0) == (want == 1)
        if travel == 1:                      # a quadratic in a on the edge b = const
            b = J[0] if at_lo else J[1]
            p, iv = [-c, -2*_peval(check.B, b), _peval(check.A, b)], I
        else:                                # a polynomial in b on the edge a = const
            a = I[0] if at_lo else I[1]
            p, iv = _padd(_padd(_pscale(check.A, a*a), _pscale(check.B, -2*a)), [-c]), J
        check.tests += 1
        assert _sign01(_pcompose(p, [iv[0], iv[1] - iv[0]])) == want
    arcs = list(q["right"]) + list(q["left"])
    if box["tie"] == "start":
        assert box["lead"] is None
    else:
        assert prev is not None and prev["kind"] == "fan" and prev["box"] is not None
        assert prev["end"] == q["start"] and q["origin"] == "fan"
        arcs += [prev["right"][-1], prev["left"][-1]]
        before = prev["box"]
        if box["tie"] == "same":
            assert (before["lateral"], before["sign"]) == (box["lateral"], box["sign"])
            assert box["lead"] is None
        else:
            assert box["tie"] == "flip" and before["lateral"] != box["lateral"]
            assert before["other"] == box["sign"]
            t = travel                       # the new travel coordinate: 0 is a, 1 is b
            assert box["lo"][t] <= before["hi"][t] and before["lo"][t] <= box["hi"][t]
            assert box["lead"] == (None if tops[0] == tops[1]
                                   else "left" if tops[0] > tops[1] else "right")
    for arc in arcs:
        for j, iv in ((0, I), (1, J)):
            p0, m0, p1, m1 = (Fraction(arc[i + j]) for i in (0, 2, 4, 6))
            for c in (p0, p0 + m0/3, p1 - m1/3, p1):
                assert iv[0] < c < iv[1]


def _kinds(pieces):
    return {(q["kind"], q["origin"], q.get("entry", "")) for q in pieces}


def _pieces_fit_record(pieces, rec):
    """The pieces are those of the proved cells the record counts."""
    fan = [q["cell"] for q in pieces if q["kind"] == "fan"]
    graph = {q["cell"] for q in pieces if q["kind"] == "graph"}
    assert len(fan) == len(set(fan)) == rec["fan_cells"]
    assert len(graph) == rec["graph_cells"] and not graph & set(fan)
    broken = {b["cell"] for b in rec["breaks"]}
    assert not (graph | set(fan)) & broken
    assert (graph | set(fan)) | broken == set(range(rec["cells"]))
    first = {}
    for q in pieces:
        first.setdefault(q["cell"], q)
    starts = {r["first"] for r in rec["runs"]}
    for cell, q in first.items():                        # a run begins tied to nothing
        assert (q["origin"] in ("seed", "walls")) == (cell in starts)
    last = {q["cell"]: q for q in pieces}
    for r in rec["runs"]:
        q = last[r["last"]]
        ends = {tuple(r["exit"]["right"]), tuple(r["exit"]["left"])}
        assert ends == (set(q["end"]) if q["kind"] == "fan" else {q["upper"], q["lower"]})


def _recheck_ladder(m, ref, Y, skip, tail, max_cells, gap, walls, batch=3):
    lad = _run_ladder(ref, Y, skip, tail, max_cells, gap, walls, batch)
    rec, pieces = lad.record(), lad.pieces()
    if "note" in rec:
        assert pieces == []
        return set(), 0
    assert lad.pieces() == pieces
    _pieces_fit_record(pieces, rec)
    check = _Recheck(m)
    check.pieces(pieces, walls)
    arcs = sum(len(q["right"]) + len(q["left"]) for q in pieces if q["kind"] == "fan")
    cells = [q for q in pieces if q["kind"] == "graph"]
    assert check.tests == 2*arcs + 4*len(cells) + 2*sum(q["entry"] == "edge" for q in cells)
    assert check.tests <= rec["tests"]                   # the ladder also asked what failed
    return pieces, check.tests


def test_pieces_repeat_in_fractions(d2):
    """What a ladder accepted is enough to repeat its exact tests without
    the backend: a few ladders that between them hold every kind of piece."""
    m, _ = d2
    ref = _Reference(m)
    held, tests = [], 0
    for i, j, Y, skip, tail, max_cells, gap, walls in _ladder_cases(ref):
        if (i, j) in ((1, 4), (2, 5), (6, 0)):
            pieces, count = _recheck_ladder(m, ref, Y, skip, tail, max_cells, gap, walls)
            held += pieces
            tests += count
    # a fan's window taken into the graph chart, one vertex back
    Y = _trace(ref, (-1.9475432416443912, -0.9163509976807593), 1500, 0.05)
    pieces, count = _recheck_ladder(m, ref, Y, 0, 0, 80, 0.05, None)
    held += pieces
    tests += count
    assert tests > 2000
    assert _kinds(held) == {
        ("fan", "seed", ""), ("fan", "walls", ""), ("fan", "fan", ""),
        ("fan", "graph", ""), ("graph", "seed", "fresh"), ("graph", "walls", "edge"),
        ("graph", "fan", "window"), ("graph", "graph", "window"),
        ("graph", "graph", "continue")}, _kinds(held)
    # the repetition can say no: a fan with its walls exchanged, a graph cell
    # run against the flow
    check = _Recheck(m)
    fan = next(q for q in held if q["kind"] == "fan" and q["right"] and q["left"])
    check.fan(fan)
    with pytest.raises(AssertionError):
        check.fan(dict(fan, right=fan["left"], left=fan["right"],
                       start=fan["start"][::-1], end=fan["end"][::-1]))
    cell = next(q for q in held if q["kind"] == "graph" and q["entry"] == "continue")
    check.graph(cell)
    with pytest.raises(AssertionError):
        check.graph(dict(cell, v0=cell["v1"], v1=cell["v0"], slope=cell["slope"][::-1],
                         e_in=cell["e_out"], e_out=cell["e_in"]))


@pytest.mark.slow
def test_pieces_repeat_in_fractions_every_ladder(d2):
    m, _ = d2
    ref = _Reference(m)
    tests = 0
    for i, j, Y, skip, tail, max_cells, gap, walls in _ladder_cases(ref):
        tests += _recheck_ladder(m, ref, Y, skip, tail, max_cells, gap, walls,
                                 batch=1 + j)[1]
    assert tests > 30000


def test_pieces_of_a_ladder_part_way(d2):
    m, _ = d2
    ref = _Reference(m)
    Y = _trace(ref, (0.7, 0.4), 60, 0.05)
    trace = np.array(Y, dtype=float)
    lad = ref.plan.ladder(ref.kernel, ref.C, trace, len(Y) - 5, 0, 10, 0.3)
    assert lad.pieces() == []                            # too short: nothing
    lad = ref.plan.ladder(ref.kernel, ref.C, trace, 0, 0, 30, 0.3)
    assert lad.pieces() == []                            # nothing attempted yet
    lad.advance(4)
    part = lad.pieces()
    _pieces_fit_record(part, lad.record())
    assert part and {q["cell"] for q in part} <= set(range(4))
    while not lad.advance(5):
        pass
    whole = lad.pieces()
    assert whole[:len(part)] == part                     # pieces are only added
    _pieces_fit_record(whole, lad.record())
    # wall vertices that are not numbers leave no piece for the cell they break
    nan = (math.nan, math.nan)
    lad = _run_ladder(ref, Y, 0, 0, 30, 0.3, (nan, nan))
    assert all(q["cell"] > 0 for q in lad.pieces())
    assert "nan" not in repr(lad.pieces())


def test_boxes_repeat_in_fractions(d2):
    """The box of every fan piece that has one, and the way it ties the piece
    to the one before, hold again without the backend."""
    m, _ = d2
    ref = _Reference(m)
    check = _Recheck(m)
    ties, fans, held = {}, 0, []
    for i, j, Y, skip, tail, max_cells, gap, walls in _ladder_cases(ref):
        if (i, j) not in ((1, 3), (2, 3), (5, 0), (5, 3)):
            continue
        prev = None
        for q in _run_ladder(ref, Y, skip, tail, max_cells, gap, walls, 3).pieces():
            if q["kind"] == "fan":
                fans += 1
                if q["box"] is not None:
                    _recheck_box(check, q, prev)
                    ties[q["box"]["tie"]] = ties.get(q["box"]["tie"], 0) + 1
                    held.append((q, prev))
            else:
                assert "box" not in q
            prev = q
    boxed = sum(ties.values())
    assert boxed >= 100 and fans > boxed, (ties, fans)       # some pieces have no box
    assert ties["same"] >= 50 and ties["flip"] >= 2 and ties["start"] >= 3, ties
    assert 4*boxed <= check.tests <= 6*boxed
    # the repetition can say no: the other sign, and a box too small for its arcs
    q, prev = next(h for h in held if h[0]["box"]["tie"] == "same")
    box = q["box"]
    with pytest.raises(AssertionError):
        _recheck_box(check, dict(q, box=dict(box, sign=-box["sign"])), prev)
    mid = tuple(0.5*(lo + hi) for lo, hi in zip(box["lo"], box["hi"]))
    with pytest.raises(AssertionError):
        _recheck_box(check, dict(q, box=dict(box, hi=mid)), prev)


def _recheck_free(check, q):
    """No critical point in a piece: B N, N = A'B - 2 B'A, keeps one sign on
    the interval of b the piece reports, and the piece's b-values are in it."""
    lo, hi = (Fraction(v) for v in q["free"])
    assert lo < hi
    n = _padd(_pmul(check.Ap, check.B), _pscale(_pmul(check.Bp, check.A), -2))
    check.tests += 1
    assert _sign01(_pcompose(_pmul(check.B, n), [lo, hi - lo])) != 0
    if q["kind"] == "fan":
        for arc in list(q["right"]) + list(q["left"]):
            p0, m0, p1, m1 = (Fraction(arc[i + 1]) for i in (0, 2, 4, 6))
            assert all(lo <= c <= hi for c in (p0, p0 + m0/3, p1 - m1/3, p1))
        return
    xi = 1 if q["chart"] == "b" else 0
    x0, x1 = Fraction(q["v0"][xi]), Fraction(q["v1"][xi])
    y0, y1 = Fraction(q["v0"][1 - xi]), Fraction(q["v1"][1 - xi])
    dx = x1 - x0
    t_in, e_in, e_out = (Fraction(*q[k]) for k in ("t_in", "e_in", "e_out"))
    if xi == 1:
        assert lo < x0 + t_in*dx < hi and lo < x1 < hi
        return
    u, v = Fraction(q["slope"][0])*dx, Fraction(q["slope"][1])*dx
    hs = _pcompose([y0, u, 3*(y1 - y0) - 2*u - v, 2*(y0 - y1) + u + v], [t_in, 1 - t_in])
    for sign in (+1, -1):
        c = _padd(hs, _pscale([e_in, e_out - e_in], sign))
        c = c + [Fraction(0)]*(4 - len(c))
        for pt in (c[0], c[0] + c[1]/3, c[0] + 2*c[1]/3 + c[2]/3, sum(c)):
            assert lo < pt < hi


def test_free_repeats_in_fractions(d2):
    """Where a piece reports that it holds no critical point, the test behind
    that holds again without the backend."""
    m, _ = d2
    ref = _Reference(m)
    check = _Recheck(m)
    kinds, pieces = {}, 0
    for i, j, Y, skip, tail, max_cells, gap, walls in _ladder_cases(ref):
        if (i, j) not in ((1, 3), (1, 4), (2, 5), (5, 3), (6, 0)):
            continue
        for q in _run_ladder(ref, Y, skip, tail, max_cells, gap, walls, 3).pieces():
            pieces += 1
            if q["free"] is not None:
                _recheck_free(check, q)
                key = q["kind"] + (" " + q["chart"] if q["kind"] == "graph" else "")
                kinds[key] = kinds.get(key, 0) + 1
    assert kinds.get("fan", 0) >= 50 and pieces > sum(kinds.values()) >= 100, (kinds, pieces)
    assert any(k.startswith("graph") for k in kinds), kinds
    # the repetition can say no: an interval of b that holds every critical point
    n = _padd(_pmul(check.Ap, check.B), _pscale(_pmul(check.Bp, check.A), -2))
    assert _sign01(_pcompose(_pmul(check.B, n), [Fraction(-50), Fraction(100)])) == 0


def _recheck_straight(check, q):
    """A fan piece read with straight rungs, as a run by itself in the chart
    the backend reports (isabelle/Straight.thy, isabelle/Certificate.thy): the
    travel coordinate monotone along every arc, the entry and the exit
    segment, the bands with a box each, the travel component of F on every
    box, the entry segment crossed, the arcs opposite it on their side of its
    line.  Returns the number of bands."""
    st = q["straight"]
    la = 0 if st["lateral"] == "a" else 1                # index of the lateral coordinate
    tr, sg = 1 - la, st["sign"]
    assert sg in (1, -1)
    walls = []
    for name in ("right", "left"):
        arcs = []
        for arc in q[name]:
            c = [check.hermite(arc[j], arc[2 + j], arc[4 + j], arc[6 + j]) for j in (0, 1)]
            check.tests += 1
            assert _sign01(_pderiv(c[tr])) == sg         # travel coordinate monotone
            arcs.append((c, 0))
        walls.append(arcs)
    assert walls[0] and walls[1]
    r0 = [walls[0][0][0][j][0] for j in (0, 1)]
    l0 = [walls[1][0][0][j][0] for j in (0, 1)]
    re = [sum(walls[0][-1][0][j]) for j in (0, 1)]
    le = [sum(walls[1][-1][0][j]) for j in (0, 1)]
    assert r0[tr] != l0[tr] and re[tr] != le[tr]

    def segment(p, r):
        return [[p[j], r[j] - p[j]] for j in (0, 1)]

    ws = 1 if sg*r0[tr] < sg*l0[tr] else 0               # the wall that starts later
    entry = segment(r0, l0) if ws == 1 else segment(l0, r0)
    we = 0 if sg*re[tr] < sg*le[tr] else 1               # the wall that ends first
    leave = segment(re, le) if we == 0 else segment(le, re)
    assert check.cross(entry[0], entry[1]) == (RIGHT if ws == 0 else LEFT)
    walls[ws].insert(0, (entry, 1))
    walls[we].append((leave, 2))
    right_high = sg*(1 if la == 0 else -1) > 0

    def bezier(c):
        c = c + [Fraction(0)]*(4 - len(c))
        return [c[0], c[0] + c[1]/3, c[0] + 2*c[1]/3 + c[2]/3, sum(c)]

    i, t, bands = [0, 0], entry[tr][0], 0
    while i[0] < len(walls[0]) and i[1] < len(walls[1]):
        x = [walls[0][i[0]], walls[1][i[1]]]
        ends = [sum(x[w][0][tr]) for w in (0, 1)]
        order = (sg*ends[0] > sg*ends[1]) - (sg*ends[0] < sg*ends[1])
        e = ends[0] if order <= 0 else ends[1]
        assert sg*t < sg*e
        pts = [[v for w in (0, 1) for v in bezier(x[w][0][j])] for j in (0, 1)]
        lo, hi = [min(p) for p in pts], [max(p) for p in pts]
        wide = max(hi[0] - lo[0], hi[1] - lo[1])
        assert wide > 0
        for j in (0, 1):
            margin = (hi[j] - lo[j])/8 + wide/64
            lo[j], hi[j] = lo[j] - margin, hi[j] + margin
        over_b = [lo[1], hi[1] - lo[1]]
        if tr == 1:                                      # F_b = a (2 B' - a A')
            side = 1 if lo[0] > 0 else -1 if hi[0] < 0 else 0
            assert side != 0
            for a in (lo[0], hi[0]):
                check.tests += 1
                assert side*_sign01(_pcompose(
                    _padd(_pscale(check.Bp, 2), _pscale(check.Ap, -a)), over_b)) == sg
        else:                                            # F_a = 2 (B - a A)
            for a in (lo[0], hi[0]):
                check.tests += 1
                assert _sign01(_pcompose(
                    _padd(check.B, _pscale(check.A, -a)), over_b)) == sg
        for w in (0, 1):
            if x[w][1] == 1:                             # the entry segment in this band
                s, o = x[w][0], [c + [Fraction(0)]*(4 - len(c)) for c in x[1 - w][0]]
                h = [s[tr][1]*o[la][k] - s[la][1]*o[tr][k] for k in range(4)]
                h[0] += s[la][1]*s[tr][0] - s[tr][1]*s[la][0]
                want = -sg if (w == 0) == right_high else sg
                check.tests += 1
                assert _sign01(h[1:] if h[0] == 0 else h) == want
        t, bands = e, bands + 1
        if order <= 0:
            i[0] += 1
        if order >= 0:
            i[1] += 1
    assert i == [len(walls[0]), len(walls[1])]           # the walls end together
    return bands


def test_straight_repeats_in_fractions(d2):
    """The chart in which a fan piece is proved with straight rungs holds
    again without the backend, piece by piece."""
    m, _ = d2
    ref = _Reference(m)
    check = _Recheck(m)
    fans, bands, held, charts = 0, 0, [], {}
    for i, j, Y, skip, tail, max_cells, gap, walls in _ladder_cases(ref):
        if (i, j) not in ((1, 3), (2, 3), (5, 0), (5, 3)):
            continue
        for q in _run_ladder(ref, Y, skip, tail, max_cells, gap, walls, 3).pieces():
            if q["kind"] != "fan":
                assert "straight" not in q
                continue
            fans += 1
            if q["straight"] is not None:
                bands += _recheck_straight(check, q)
                key = (q["straight"]["lateral"], q["straight"]["sign"])
                charts[key] = charts.get(key, 0) + 1
                held.append(q)
    assert len(held) >= 150 and fans >= len(held), (fans, len(held))
    assert {lateral for lateral, _ in charts} == {"a", "b"}, charts
    assert bands >= 4*len(held) and check.tests >= 2*bands, (bands, check.tests)
    # the repetition can say no: the other direction, and the walls exchanged
    q = held[0]
    st = q["straight"]
    with pytest.raises(AssertionError):
        _recheck_straight(check, dict(q, straight=dict(st, sign=-st["sign"])))
    with pytest.raises(AssertionError):
        _recheck_straight(check, dict(q, right=q["left"], left=q["right"]))
