"""Checked axis and oblique fences for a saddle-to-minimum connection."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import isfinite, ulp
from time import perf_counter

import numpy as np

from . import _poly as P, gauss, launch, merge_tree, oblique, sturm
from .trace_fence import (
    Chart, Fence, ORDERS as _ORDERS, affine, axis_charts, axis_entrance,
    axis_step_floor, controls as _controls, encloses_rung, horner as _horner,
    initial_axis_step, midpoint as _midpoint, project_rung, propose_fence,
    rung_deviation, snap as _snap, symmetric_fence, width_squared as _width_squared,
)


class TraceRefused(ArithmeticError):
    def __init__(self, detail, *, narrowed=False, pieces=0, launch_witness=None, proposals=0):
        super().__init__(detail)
        self.narrowed = narrowed
        self.pieces = pieces
        self.launch_witness = launch_witness
        self.proposals = proposals


class RungWidened(TraceRefused):
    """A checked axis continuation widened enough to try the close-pass tracer."""


class _TravelBudgetExhausted(Exception):
    pass


@dataclass(frozen=True)
class Connection:
    launch: launch.CheckedLaunch
    fences: tuple[Fence, ...]
    level: Q
    minimum: int
    proposals: int


class _Checks:
    def __init__(self, model, enumeration, *, tree=None):
        self.model = model
        self.native = launch._native
        self.plan = launch._field(model).plan
        if tree is None:
            tree = merge_tree.build(model, enumeration)
        self.regions = [
            (component, merge_tree.level_polynomial(model, component.level))
            for components in reversed(tree.components) for component in components
            if component.bounded and not component.saddles and len(component.minima) == 1
        ]

    def arc(self, a, b, forms):
        try:
            return tuple(self.plan.arc(a, b, forms))
        except ArithmeticError:
            return ()

    def capture(self, rung):
        (a0, b0), (a1, b1) = rung
        a, b = (a0, a1-a0), (b0, b1-b0)
        A, B = (affine(p, *b) for p in (self.model.alpha, self.model.beta))
        loss = P.add((self.model.C,), P.sub(P.mul(A, P.mul(a, a)), P.scale(P.mul(B, a), 2)))
        mid = (b0 + b1) / 2
        for region, level_poly in self.regions:
            if not region.lo < mid < region.hi:
                continue
            if self.native.polynomial_sign_unit(P.sub((region.level,), loss)) != 1:
                continue
            if region.sample != mid and sturm.count_roots(level_poly, *sorted((region.sample, mid))):
                continue
            return region.level, region.minima[0]
        return None

    def accepts(self, fence, rung, travel=None):
        chart, x, h, lo, hi = fence.chart, fence.x, fence.h, fence.lo, fence.hi
        if h <= 0 or not (P.eval_at(lo, 0) < P.eval_at(hi, 0) and sum(lo) < sum(hi)):
            return False
        if len(P.sub(hi, lo)) > 2:
            return False
        projected = project_rung(chart, rung, x, h)
        (s, v), (ss, vv) = projected
        if not 0 <= min(s, ss) <= max(s, ss) <= 1:
            return False
        if s == ss:
            if not P.eval_at(lo, s) < min(v, vv) <= max(v, vv) < P.eval_at(hi, s):
                return False
        elif not encloses_rung(projected, lo, hi, self.native.polynomial_sign_unit):
            return False
        cross = (("cross",),)
        sign = chart.sign
        if chart.weight:
            (a0, b0), (a1, b1) = rung
            travel_form = (("linear", chart.weight, sign),)
            if self.arc((a0, a1-a0), (b0, b1-b0), travel_form) != (1,):
                return False
            if not fence.wall_signs_match(self.arc, cross, (-sign,), (sign,)):
                return False
            return self.oblique_travel(chart, lo, hi, x, h, travel)
        longitudinal = (sign*x, sign*h)
        if chart.dim:
            if not (min(_controls(lo)) > 0 or max(_controls(hi)) < 0):
                return False
            forms = (*cross, ("linear", 0, sign))
            return fence.wall_signs_match(self.arc, forms, (-sign, 1), (sign, 1))
        if not fence.wall_signs_match(self.arc, cross, (sign,), (-sign,)):
            return False
        lower, upper = min(_controls(lo)), max(_controls(hi))
        forms = (("linear", sign, 0),)
        return all(self.arc((a,), (lower, upper-lower), forms) == (1,)
                   for a in (longitudinal[0], sum(longitudinal)))

    def oblique_travel(self, chart, lo, hi, x, h, travel):
        if travel is None:
            travel = oblique.ObliqueTravelPlan(self.model.alpha, self.model.beta,
                                               chart.weight, chart.sign).positive_box

        def cover(lower, upper, x, h, level):
            larc, uarc = chart.arc((x, h), lower), chart.arc((x, h), upper)
            a, b = (_controls(larc[i]) + _controls(uarc[i]) for i in (0, 1))
            if travel(min(a), max(a), min(b), max(b)):
                return True
            if level == 7:
                return False
            if level % 3 < 2:
                return all(cover(affine(lower, offset, Q(1, 2)), affine(upper, offset, Q(1, 2)),
                                 x+h*offset, h/2, level+1) for offset in (Q(0), Q(1, 2)))
            mid = P.scale(P.add(lower, upper), Q(1, 2))
            return cover(lower, mid, x, h, level+1) and cover(mid, upper, x, h, level+1)

        return cover(lo, hi, x, h, 0)


class _Field:
    def __init__(self, model):
        A, B = model.alpha, model.beta
        polys = (A, B, P.deriv(A), P.deriv(B), P.deriv(P.deriv(A)), P.deriv(P.deriv(B)))
        self.polys = tuple(tuple(map(float, p)) for p in polys)

    def values(self, a, b):
        A, B, dA, dB, ddA, ddB = (_horner(p, b) for p in self.polys)
        return (2*(B-a*A), a*(2*dB-a*dA), -2*A, 2*(dB-a*dA), a*(2*ddB-a*ddA))

    def slope(self, chart, x, y, *, jac=False):
        a, b = chart.inverse(x, y)
        fa, fb, aa, ab, bb = self.values(a, b)
        s, w = chart.sign, float(chart.weight)
        if w:
            by = -w*s
            fx, fy = w*fa+s*fb, fa
            dy = aa+by*ab
            dx = w*dy+s*(ab+by*bb)
        elif chart.dim:
            fx, fy, dx, dy = s*fb, fa, s*ab, aa
        else:
            fx, fy, dx, dy = s*fa, fb, s*ab, bb
        if fx <= 0 or not isfinite(fx) or not isfinite(fy):
            raise ArithmeticError("nonpositive graph travel")
        return (dy - fy/fx*dx)/fx if jac else fy/fx

    def proposal(self, chart, x, y, h, method):
        def roundoff(_x, v):
            if chart.weight:
                return np.abs(np.spacing(float(chart.origin[0]) + v)) + ulp(float(chart.origin[1]))
            return np.abs(np.spacing(v))

        step = gauss.step(lambda t, v: [self.slope(chart, t, v[0])], *map(float, (x, y, h)),
                          method=method, jac=lambda t, v: [[self.slope(chart, t, v[0], jac=True)]],
                          stage_roundoff=roundoff)
        weights = (step.h * (_dense_weights(method) @ step.K[:, 0]))[1:]
        if method == "gl4" and not chart.weight:
            return y, *map(Q, map(float, weights))
        end = sum(map(float, weights))
        mid = sum(float(value)/2**i for i, value in enumerate(weights, 1))
        quadratic = 2*(end - 2*mid)
        return y, Q(end-quadratic), Q(quadratic)


@lru_cache(maxsize=3)
def _dense_weights(method):
    nodes, _, _ = gauss._TABLEAU[method]
    basis = []
    for i, node in enumerate(nodes):
        poly = np.polynomial.Polynomial.fromroots([c for j, c in enumerate(nodes) if j != i])
        basis.append((poly / poly(node)).integ().coef)
    return np.array(basis).T


class _Budget:
    def __init__(self, seconds, proposals, *, deadline=None):
        self.deadline = perf_counter() + seconds
        if deadline is not None:
            self.deadline = min(self.deadline, deadline)
        self.limit = proposals
        self.proposals = 0

    def available(self):
        return self.proposals < self.limit and perf_counter() < self.deadline


def _fit(rung, chart, x, h, curve, field, checks, travel=None):
    projected = project_rung(chart, rung, x, h)
    (s, v), (ss, vv) = projected
    errors = tuple(map(abs, _controls(rung_deviation(projected, curve))))
    scale = float(h)*field.slope(chart, float(x+h/2), float(P.eval_at(curve, Q(1, 2))), jac=True)
    if chart.weight:
        padding = 8*Q(ulp(float(chart.origin[0] + (v+vv)/2)))
        hint = max(.03125, 1/(1-scale)) if scale < 0 else min(16., 1+2*scale)
        for ratio in map(Q, dict.fromkeys((hint, .5, .25, .125, 1., .0625, 1.5, 2., 4., 8., 16.))):
            width = max(e/(1-t+ratio*t) for e, t in zip(errors, (s, (s+ss)/2, ss)))
            for inflation in (Q(1), Q(9, 8), Q(5, 4)):
                start = _snap(width*inflation+padding, 1)
                fence = symmetric_fence(chart, x, h, curve, start, _snap(start*ratio, 1))
                if checks.accepts(fence, rung, travel):
                    return fence
    else:
        padding = 8*Q(ulp(float(curve[0])))
        width = _snap(max(max(errors), padding) + padding, 1)
        hint = max(.125, 1/(1-scale)) if scale < 0 else min(16., 1+2*scale)
        for ratio in map(Q, dict.fromkeys((hint, .5, 1., 2., 4., 16.))):
            fence = symmetric_fence(chart, x, h, curve, width, _snap(max(width*ratio, padding), 1))
            if checks.accepts(fence, rung):
                return fence
    return None


def _axis_step(rung, previous, field, checks, budget):
    mid = _midpoint(rung)
    F = field.values(*map(float, mid))[:2]
    for chart in axis_charts(F, previous):
        start, span, uncertainty = axis_entrance(chart, rung)
        h = (2*previous.h if previous is not None and previous.chart == chart
             else initial_axis_step(start, span, uncertainty))
        floor = axis_step_floor(start, span)
        for _ in range(20):
            if h <= floor or not budget.available():
                break
            fence = propose_fence(rung, chart, start, mid[1-chart.dim], h,
                                  field, checks, budget, _fit)
            if fence is not None:
                return fence
            h /= 2
    return None


def _axis_chain(rung, field, checks, budget, first=None, *, on_rung=None):
    fences = [] if first is None else [first]
    if first is not None:
        rung = first.exit_rung()
    while budget.available():
        count = len(fences)
        if count < 3 or count % 8 == 0:
            fate = checks.capture(rung)
            if fate is not None:
                return tuple(fences), fate
        if on_rung is not None:
            on_rung(fences, rung)
        fence = _axis_step(rung, fences[-1] if fences else None, field, checks, budget)
        if fence is None:
            break
        fences.append(fence)
        rung = fence.exit_rung()
    return tuple(fences), None


def _widened_after_handoff(fences, rung, launch_width_squared):
    """Detect widening that starts after the first axis handoff."""
    if len(fences) < 4:
        return False
    first, second, third = (f.chart.dim for f in fences[-3:])
    if first != second or second != third or any(f.chart.dim == first for f in fences[:-3]):
        return False
    first_squared = _width_squared(fences[0].exit_rung())
    handoff_squared = _width_squared(fences[-4].exit_rung())
    if 4 * handoff_squared > 9 * first_squared:
        return False
    width_squared = _width_squared(rung)
    previous_squared = _width_squared(fences[-2].exit_rung())
    return width_squared >= 16 * launch_width_squared and 4 * width_squared >= 9 * previous_squared


def _oblique_bridge(rung, saddle, field, checks, budget):
    mid = _midpoint(rung)
    a, b = map(float, mid)
    fa, fb, aa, ab, _ = field.values(a, b)
    sign = 1 if fb > 0 else -1
    tangent = Q(round((-ab/aa)*2**20), 2**20) if aa else Q(0)
    (a0, b0), (a1, b1) = rung
    normal_a, normal_b = b0-b1, a1-a0
    if float(normal_a)*fa + float(normal_b)*fb < 0:
        normal_a, normal_b = -normal_a, -normal_b
    directions = [(sign*tangent, sign)]
    if normal_b:
        normal_sign = 1 if normal_b > 0 else -1
        p = normal_a/abs(normal_b)
        directions.extend(((Q(round(p*64), 64), normal_sign), (p, normal_sign)))
    sa = 1 if fa > 0 else -1
    directions.extend((sa*w, sign) for w in (Q(1), Q(1, 2), Q(2), Q(1, 4), Q(4), Q(1, 8), Q(1, 32), Q(8)))
    for weight, s in dict.fromkeys(directions):
        if not weight or not budget.available():
            continue
        chart = Chart(1, s, weight, mid)
        forms = (("linear", weight, s),)
        if checks.arc((a0, a1-a0), (b0, b1-b0), forms) != (1,):
            continue
        x, high = sorted(chart.forward(*p)[0] for p in rung)
        span = high-x
        scale = max(Q(1), abs(weight))
        reach = abs(chart.forward(Q(saddle.a), Q(saddle.b))[0])
        h = max(4*span, abs(a1-a0)*scale/4, reach/2, Q(1, 2**36))
        try:
            guess = x*Q(field.slope(chart, 0., 0.))
        except ArithmeticError:
            guess = min(chart.forward(*p) for p in rung)[1]
        left = min(chart.forward(*p) for p in rung)[1]
        plan = oblique.ObliqueTravelPlan(checks.model.alpha, checks.model.beta, weight, s)
        proposed = boxes = 0

        def travel(*bounds):
            nonlocal boxes
            if boxes >= 160 or not budget.available():
                raise _TravelBudgetExhausted
            boxes += 1
            return plan.positive_box(*bounds)

        try:
            for _ in range(12):
                if h <= max(span, Q(1, 2**55)*scale):
                    break
                for y in dict.fromkeys((guess, left)):
                    for method in _ORDERS:
                        if proposed >= 96 or not budget.available():
                            raise _TravelBudgetExhausted
                        budget.proposals += 1
                        proposed += 1
                        try:
                            curve = field.proposal(chart, x, y, h, method)
                            fence = _fit(rung, chart, x, h, curve, field, checks, travel)
                        except (ArithmeticError, ValueError):
                            continue
                        if fence is not None:
                            out = fence.exit_rung()
                            handoff = _axis_step(out, None, field, checks, budget)
                            if handoff is None:
                                continue
                            tail, fate = _axis_chain(handoff.exit_rung(), field, checks, budget)
                            if fate is not None:
                                return (fence, handoff, *tail), fate
                h /= 2
        except _TravelBudgetExhausted:
            continue
    return (), None


def trace(model, enumeration, saddle, direction, *, seconds=2., proposals=3500,
          close_pass_on_widening=False, entrance_fallback=None, deadline=None,
          expected_rung=None, tree=None):
    """Try the original first fence, then checked narrower launches on refusal."""
    if not enumeration.morse or not enumeration.psi_positive:
        raise TraceRefused("the mixed-chart check requires a Morse inventory")
    budget = _Budget(seconds, proposals, deadline=deadline)
    checks = _Checks(model, enumeration, tree=tree)
    field = _Field(model)

    def try_entrance_fallback(witness):
        started = perf_counter()
        try:
            return entrance_fallback(witness, budget.proposals)
        finally:
            # The alternate tracer has its own budget. A refusal must still
            # leave the ordinary launch retry its remaining time.
            budget.deadline += perf_counter() - started
            if deadline is not None:
                budget.deadline = min(budget.deadline, deadline)

    try:
        witness, first = launch.first_fence_with_launch_retry(
            model, enumeration, saddle, direction,
            lambda rung: _axis_step(rung, None, field, checks, budget), available=budget.available,
            on_original_refusal=try_entrance_fallback if entrance_fallback is not None else None,
            expected_rung=expected_rung)
    except launch.LaunchRefused as exc:
        raise TraceRefused(str(exc), proposals=budget.proposals) from exc
    if isinstance(first, Connection):
        return first

    launch_width_squared = _width_squared(witness.rung)

    def check_widening(fences, rung):
        if _widened_after_handoff(fences, rung, launch_width_squared):
            raise RungWidened("the checked rung is widening after the axis handoff",
                              narrowed=witness.narrowed, pieces=len(fences),
                              launch_witness=witness, proposals=budget.proposals)

    probe = check_widening if close_pass_on_widening and witness.narrowed else None
    fences, fate = _axis_chain(witness.rung, field, checks, budget, first, on_rung=probe)
    if fate is None and budget.available():
        alternative, fate = _oblique_bridge(witness.rung, saddle, field, checks, budget)
        if fate is not None:
            fences = alternative
    if fate is None:
        reason = "continuation budget exhausted" if not budget.available() else "no checked capture"
        raise TraceRefused(reason, narrowed=witness.narrowed, pieces=len(fences),
                           launch_witness=witness, proposals=budget.proposals)
    return Connection(witness, fences, *fate, budget.proposals)


def replay(model, enumeration, saddle, direction, connection, *, tree=None):
    """Recheck the launch, fence walls and links, and capture for the same ODE."""
    checks = _Checks(model, enumeration, tree=tree)
    witness = connection.launch
    native = checks.plan.launch_block(
        [float(v) for point in witness.corners for v in point],
        *map(float, witness.stable_axis), float(witness.kappa), float(witness.cone_bound),
        *witness.saddle_interval, 6000)
    if (witness.direction != direction or
        witness.saddle_interval != launch.saddle_interval(model, saddle) or
        not native["orientation"] or not native["saddle_inside"] or not native["cone"] or
        not all(native["side"]) or not all(native["exit"])):
        raise TraceRefused("launch replay refused")
    edge = 0 if direction*witness.stable_axis[0] > 0 else 2
    if not witness.stable_axis[0] or witness.rung != witness.corners[edge:edge+2]:
        raise TraceRefused("launch replay has the wrong exit")
    rung = witness.rung
    for fence in connection.fences:
        if not checks.accepts(fence, rung):
            raise TraceRefused("fence replay refused")
        rung = fence.exit_rung()
    if checks.capture(rung) != (connection.level, connection.minimum):
        raise TraceRefused("capture replay refused")
    return enumeration.points[connection.minimum]
