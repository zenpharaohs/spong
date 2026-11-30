"""Propose exact rung-to-capture certificates using fences and b-chart patches.

Floating collocation proposes a center line. The entire launch edge, fence,
patch and capture box are checked over rationals. The resulting packet is
input to Isabelle's independent residual connection checker.
"""
from __future__ import annotations

from dataclasses import asdict
from fractions import Fraction as Q
from math import comb, isfinite, isqrt, lcm, ulp
from time import perf_counter

import numpy as np
from numpy.polynomial import chebyshev as cheb

from . import _poly as P, gauss, launch, merge_tree, sturm
from .signature import END_MINUS, END_PLUS
from .trace_fence import (
    Chart, GEOMETRIC_TOLERANCE, ORDERS, affine, axis_entrance, axis_step_floor,
    controls, encloses_rung, fence_plan, horner as _horner, initial_axis_step,
    integer_scale as _integers, midpoint, project_rung, rung_deviation,
    snap as _snap, symmetric_fence,
)

try:
    from . import _native
except ImportError:
    _native = None

_TUBE_DEN = 1 << 85
_SCOUT_MAX_SLOPE = 1.4
_DEGREES = (8, 12, 16, 24, 32, 40, 48, 56, 64, 80)


class TraceRefused(ArithmeticError):
    """The budget or the supported chart geometry did not yield a packet."""


class ChartHandoff(TraceRefused):
    """A guided scout stopped before it could propose a capture patch."""

    def __init__(self, cell, rung, scout_steps, *, launch_witness=None):
        super().__init__("scout did not reach a capture component for the settled minimum")
        self.cell = cell
        self.rung = rung
        self.scout_steps = scout_steps
        self.launch_witness = launch_witness


def _convolve(a, b):
    if not a or not b:
        return []
    result = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                result[i + j] += u * v
    return result


def _multiply(p, q):
    a, d = _integers(p)
    b, e = _integers(q)
    return P.trim(tuple(Q(c, d * e) for c in _convolve(a, b)))


def patch_polynomials(A, B, p, start, width):
    sign = 1 if width > 0 else -1
    a, b, da, db = (affine(v, start, width) for v in (A, B, P.deriv(A), P.deriv(B)))
    da, db = P.scale(da, sign), P.scale(db, sign)
    pda = _multiply(p, da)
    t0 = _multiply(p, P.sub(P.scale(db, 2), pda))
    t1 = P.scale(P.sub(db, pda), 2)
    t2 = P.scale(da, -1)
    v0 = P.scale(P.sub(b, _multiply(p, a)), 2 * abs(width))
    v1 = P.scale(a, -2 * abs(width))
    h0 = P.sub(_multiply(v1, t0), _multiply(v0, t1))
    h1 = P.scale(_multiply(v0, t2), -1)
    defect = P.sub(_multiply(P.deriv(p), t0), v0)
    return t0, t1, t2, h0, h1, defect


def patch_scales(A, B, p, frames, forms):
    """Common denominators for the residual checker and its primitive."""
    def product_length(n, m):
        return n+m-1 if n and m else 0

    # HOL's list operations retain trailing zeros, including in pder.
    a_len, b_len, p_len = len(A), len(B), len(p)
    pda_len = product_length(p_len, a_len)
    t0_len = product_length(p_len, max(b_len, pda_len))
    defect_len = max(product_length(p_len, t0_len), b_len, pda_len)
    divisor_scale = lcm(*range(1, product_length(defect_len, defect_len)+1))
    return (
        lcm(*(v.denominator for frame in frames for v in frame[:2])),
        lcm(*(v.denominator for frame in frames for v in frame[4:])),
        *(_integers(poly)[1] for poly in forms),
        divisor_scale,
    )


def _up(q):
    return Q(-((-q.numerator * _TUBE_DEN) // q.denominator), _TUBE_DEN)


def _sqrt_up(q):
    n = -((-q.numerator * _TUBE_DEN**2) // q.denominator)
    k = isqrt(n)
    return Q(k + (k * k < n), _TUBE_DEN)


def _bernstein(p):
    if not p:
        return ((0,), (0,))
    a, den = _integers(p)
    binom = [comb(len(a) - 1, j) for j in range(len(a))]
    factor = lcm(*binom)
    scaled = [v * (factor // c) for v, c in zip(a, binom)]
    den *= factor
    nums = [sum(comb(k, j) * scaled[j] for j in range(k + 1)) * _TUBE_DEN
            for k in range(len(a))]
    return tuple(n // den for n in nums), tuple(-((-n) // den) for n in nums)


def _split_band(band):
    def sides(row, bias):
        left, right = [row[0]], [row[-1]]
        while len(row) > 1:
            row = tuple((u + v + bias) // 2 for u, v in zip(row, row[1:]))
            left.append(row[0])
            right.append(row[-1])
        return tuple(left), tuple(reversed(right))
    l0, r0 = sides(band[0], 0)
    l1, r1 = sides(band[1], 1)
    return (l0, l1), (r0, r1)


def _primitive(defect):
    a, d = _integers(defect)
    squared = _convolve(a, a)
    m = lcm(*range(1, len(squared) + 1))
    return (0,) + tuple(c * (m // i) for i, c in enumerate(squared, 1)), m * d**2


def _dyadic_eval(poly, s):
    coefficients, den = poly
    numerator = s.numerator
    bits = s.denominator.bit_length() - 1
    value = coefficients[-1]
    for i, c in enumerate(reversed(coefficients[:-1]), 1):
        value = value * numerator + (c << (bits * i))
    return Q(value, den << (bits * (len(coefficients) - 1)))


def _slices(A, B, p, start, finish, incoming, deadline):
    *forms, defect = patch_polynomials(A, B, p, start, finish - start)
    primitive = _primitive(defect)
    entry = max(Q(1, _TUBE_DEN), _up(max(abs(p[0] - a) for a, _ in incoming)))
    frames = []
    energy_values = {}

    def energy(s):
        if s not in energy_values:
            energy_values[s] = _dyadic_eval(primitive, s)
        return energy_values[s]

    def walk(bands, s, t, error, depth):
        if perf_counter() >= deadline or depth > 18 or len(frames) >= 64:
            raise TraceRefused(f"residual subdivision stopped near {float(s):.6g}")
        margin = Q(1, 1 << 80)
        bounds = [(Q(min(lo), _TUBE_DEN) - margin, Q(max(hi), _TUBE_DEN) + margin)
                  for lo, hi in bands]
        (tlo, thi), lin, (qlo, qhi), (_, hhi), hlin = bounds
        tlin, hlin = max(map(abs, lin)), max(map(abs, hlin))
        energy_delta = energy(t) - energy(s)
        radius = _up(max(error * Q(65, 64), Q(1, 1 << 43)))
        for _ in range(12):
            lower = tlo - tlin * radius + min(0, qlo) * radius**2
            upper = thi + tlin * radius + max(0, qhi) * radius**2
            secant = hhi + hlin * radius
            if lower <= 0 or upper <= 0 or secant >= 0:
                break
            decay = -secant / upper**2
            weight = Q(17, 16) / (decay * lower**2)
            tube_sq = error**2 + weight * energy_delta
            if tube_sq < radius**2:
                end = _sqrt_up(error**2 * (1 + decay * (t-s) / 8)**-8
                               + weight * energy_delta)
                end = max(end, Q(1, _TUBE_DEN))
                frames.append((s, t, radius, end, tlo, thi, tlin, qlo, qhi, hhi, hlin))
                return end
            radius = _up(Q(9, 8) * _sqrt_up(tube_sq))
        left, right = zip(*map(_split_band, bands))
        middle = (s + t) / 2
        return walk(right, middle, t, walk(left, s, middle, error, depth + 1), depth + 1)

    end = walk(tuple(map(_bernstein, forms)), Q(0), Q(1), entry, 0)
    return frames, entry, end, patch_scales(A, B, p, frames, (*forms, defect))


class _Field:
    def __init__(self, A, B, sign):
        self.A, self.B, self.dA, self.dB = (tuple(map(float, p))
                                           for p in (A, B, P.deriv(A), P.deriv(B)))
        self.sign = sign

    def coefficients(self, x):
        return tuple(_horner(p, self.sign * x) for p in (self.A, self.B, self.dA, self.dB))

    def rhs(self, x, v):
        A, B, dA, dB = self.coefficients(x)
        a = v[0]
        travel = self.sign * a * (2 * dB - a * dA)
        normal = 2 * (B - a * A)
        if travel <= 0 or not isfinite(travel) or not isfinite(normal):
            raise TraceRefused("nonpositive travel in the numerical b-chart")
        return [normal / travel]

    def jac(self, x, v):
        A, B, dA, dB = self.coefficients(x)
        a = v[0]
        travel = a * (2 * dB - a * dA)
        if not travel:
            raise TraceRefused("zero travel in the b-chart Jacobian")
        normal = 2 * (B - a * A)
        return [[self.sign * (-2 * A * travel - 2 * normal * (dB - a * dA)) / travel**2]]

    def step(self, x, a, h, method):
        return gauss.step(self.rhs, x, a, h, method=method, jac=self.jac,
                          stage_roundoff=lambda _x, v: np.abs(np.spacing(v)))

    def slow_seed(self, x):
        A, B, dA, dB = self.coefficients(x)
        if A <= 0:
            return None
        backbone = B / A
        slope = (dB - backbone * dA) / A
        if abs(slope) > .25:
            return None
        value = backbone
        for _ in range(3):
            travel = value * (2 * dB - value * dA)
            if self.sign * travel <= 0:
                return None
            value = backbone - slope * travel / (2 * A)
        return value if isfinite(value) else None


def _sign(p, depth=10):
    return _native.polynomial_sign_unit(p, depth)


def _rung_loss(m, lo, hi, b):
    a = (lo, hi-lo)
    A, B = (P.eval_at(p, b) for p in (m.alpha, m.beta))
    return P.add((m.C,), P.sub(P.scale(P.mul(a, a), A), P.scale(a, 2 * B)))


def _fence(m, field, rung, deadline):
    sign = field.sign
    chart = Chart(1, sign)
    x, span, uncertainty = axis_entrance(chart, rung)
    center, _ = midpoint(rung)
    h = initial_axis_step(x, span, uncertainty)
    floor = axis_step_floor(x, span)
    plan = fence_plan(_native, m)
    forms = (("cross",), ("linear", 0, sign))
    for _ in range(20):
        if h <= floor or perf_counter() >= deadline:
            break
        projected = project_rung(chart, rung, x, h)
        for method in ORDERS:
            try:
                step = field.step(float(x), float(center), float(h), method)
                end = Q(float(step.y1[0])) - center
                mid = Q(float(step.dense(.5)[0])) - center
                c2 = 2 * (end - 2 * mid)
                curve = (center, end-c2, c2)
                gap = max(map(abs, controls(rung_deviation(projected, curve))))
                ulps = Q(ulp(float(center))) * 8
                gap = _snap(max(gap, ulps) + ulps, 1)
                J = float(h) * field.jac(float(x+h/2), [float(P.eval_at(curve, Q(1, 2)))])[0][0]
                ratio_hint = max(.125, 1/(1-J)) if J < 0 else min(16., 1+2*J)
                for ratio in dict.fromkeys((ratio_hint, .5, 1., 2., 4., 16.)):
                    exit_gap = _snap(max(gap * Q(ratio), ulps), 1)
                    fence = symmetric_fence(chart, x, h, curve, gap, exit_gap)
                    if not encloses_rung(projected, fence.lo, fence.hi, _sign):
                        continue
                    if not fence.wall_signs_match(plan.arc, forms, (-sign, 1), (sign, 1)):
                        continue
                    if not all(_rung_forward(m, fence.section(t), sign*(x+t*h), sign)
                               for t in (Q(0), Q(1))):
                        continue
                    return dict(axis="b", sign=sign, x=x, h=h, lo=fence.lo, hi=fence.hi,
                                method=method), fence.exit_rung()
            except (ArithmeticError, ValueError):
                continue
        h /= 2
    raise TraceRefused("no checked b-chart fence enclosed the original launch rung")


def _rung_forward(m, ends, b, sign):
    lo, hi = ends
    a = (lo, hi-lo)
    dA, dB = (P.eval_at(P.deriv(p), b) for p in (m.alpha, m.beta))
    travel = P.mul(a, P.sub((2*dB,), P.scale(a, dA)))
    return lo < hi and _sign(travel) == sign


def _scout(m, field, incoming, regions, deadline):
    b0 = incoming[0][1]
    x = field.sign * float(b0)
    a = float((incoming[0][0] + incoming[1][0]) / 2)
    scale = max(1., abs(x))
    limit = scale / 128
    h = limit
    xx, aa = [x], [a]
    boxes = [(float(c.lo), float(c.hi), float(c.level)) for c in regions]
    cost = float(m.C)
    for _ in range(840):
        if perf_counter() >= deadline:
            break
        try:
            nxt = x+h
            predicted = None
            if field.jac(x,[a])[0][0] * limit < -8:
                seed = field.slow_seed(x)
                if seed is not None and abs(seed-a) <= abs(seed)/64:
                    nxt = x+limit
                    predicted = field.slow_seed(nxt)
            if predicted is None:
                nxt = x+h
                z = float(field.step(x, a, h, "gl6").y1[0])
            else:
                z = predicted
            if abs(field.rhs(nxt, [z])[0]) > _SCOUT_MAX_SLOPE:
                if len(xx) >= 4:
                    break
                raise TraceRefused("projected turn in scout")
        except (ArithmeticError, ValueError):
            h /= 2
            if h < scale / 2**18:
                break
            continue
        x, a = nxt, z
        xx.append(x)
        aa.append(a)
        A, B, *_ = field.coefficients(x)
        loss = cost + a * (a * A - 2 * B)
        b = field.sign * x
        if len(xx) >= 4 and any(lo < b < hi and loss + 1e-7 * max(1., abs(loss)) < c
                               for lo, hi, c in boxes):
            break
        h = min(limit, 1.5*h)
        if x - xx[0] > 4*scale:
            break
    if len(xx) < 5:
        raise TraceRefused("the b-chart scout made insufficient progress")
    return xx, aa


def _fit(field, x, a, degree):
    t = (1 - np.cos(np.pi * np.arange(degree+1)/degree)) / 2
    s = 2*t-1
    basis = cheb.chebvander(s, degree)
    derivative = np.column_stack([2*cheb.chebval(s, cheb.chebder(c)) for c in np.eye(degree+1)])
    coord = x[0] + (x[-1]-x[0])*t
    h = x[-1]-x[0]
    guess = np.interp(coord, x, a)
    coefficients = gauss._guarded_linear_solve(basis, guess)
    A, B, dA, dB = (np.polynomial.polynomial.polyval(field.sign*coord, p or (0.,))
                    for p in (field.A, field.B, field.dA, field.dB))
    for _ in range(16):
        y, dy = basis@coefficients, derivative@coefficients
        T = field.sign*y*(2*dB-y*dA)
        U = 2*(B-A*y)
        residual = T*dy-h*U
        jacobian = T[:, None]*derivative + (
            2*field.sign*(dB-y*dA)*dy + 2*h*A)[:, None]*basis
        residual[0] = y[0]-a[0]
        jacobian[0] = basis[0]
        delta = gauss._guarded_linear_solve(jacobian, residual)
        coefficients -= delta
        if not np.all(np.isfinite(coefficients)):
            raise TraceRefused("nonfinite Chebyshev fit")
        if np.max(np.abs(delta)) < 3e-16:
            break
    t = (1 - np.cos(np.pi*(np.arange(2*len(coefficients)+17)+.5)/(2*len(coefficients)+17))) / 2
    coord = field.sign * (x[0]+h*t)
    y = cheb.chebval(2*t-1, coefficients)
    dy = 2*cheb.chebval(2*t-1, cheb.chebder(coefficients))
    A, B, dA, dB = (np.polynomial.polynomial.polyval(coord, p or (0.,))
                    for p in (field.A, field.B, field.dA, field.dB))
    T = field.sign*y*(2*dB-y*dA)
    if not np.all(T > 0):
        raise TraceRefused("off-grid travel is nonpositive")
    U = 2*(B-A*y)
    curvature = h*(-2*A*T-U*2*field.sign*(dB-y*dA))/T**2
    estimate = float(np.max(np.abs(dy-h*U/T)/np.maximum(1., -curvature)))
    return coefficients, estimate, float(np.sum(np.abs(coefficients[-4:])))


def _power_cheb(coefficients):
    prev, current = (Q(1),), (Q(-1), Q(2))
    result = (Q(float(coefficients[0])),)
    for c in coefficients[1:]:
        result = P.add(result, P.scale(current, Q(float(c))))
        prev, current = current, P.sub(P.mul((Q(-2), Q(4)), current), prev)
    return result


def _capture_box(m, region, point, center, radius, b):
    if not region.lo < b < region.hi:
        return None
    lo, hi = center-radius, center+radius
    A, B = (P.eval_at(p, b) for p in (m.alpha, m.beta))
    bottom = max(m.C + a*(A*a-2*B) for a in (lo, hi))
    if bottom >= region.level:
        return None
    midpoint = (bottom+region.level)/2
    level = Q(float(midpoint))
    if not bottom < level < region.level:
        level = midpoint
    if _sign(P.sub((level,), _rung_loss(m, lo, hi, b)), 2) != 1:
        return None

    # The merge tree's outer enclosures may be much wider than the adjacent
    # roots. Locate the actual walls at a level strictly above the exit rung.
    wall = merge_tree.level_polynomial(m, level)
    roots = [sturm.refine(wall, iv, Q(1, 2**36))
             for iv in sturm.isolate_roots(wall)]
    left = max((iv for iv in roots if iv.hi < b), key=lambda iv: iv.hi, default=None)
    right = min((iv for iv in roots if b < iv.lo), key=lambda iv: iv.lo, default=None)
    if left is None or right is None:
        return None
    bl = left.lo if not left.exact else left.lo - max(abs(left.lo), 1)/4096
    bh = right.hi if not right.exact else right.hi + max(abs(right.hi), 1)/4096
    if P.eval_at(wall, bl) <= 0 or P.eval_at(wall, bh) <= 0:
        return None
    width = _snap(2 * max(abs(lo), abs(hi), abs(Q(point.a)), Q(1, 1 << 20)), 1)
    chart_A, chart_B = (affine(poly, bl, bh-bl) for poly in (m.alpha, m.beta))
    for _ in range(20):
        if all(_sign(P.add((m.C-level,), P.sub(P.scale(chart_A, side**2),
                                              P.scale(chart_B, 2*side))), 12) == 1
               for side in (-width, width)):
            return (-width, width, bl, bh), level
        width *= 2
    return None


def _ray_positive(p, x, direction):
    shifted = affine(p, x, Q(direction))
    return bool(shifted) and shifted[0] > 0 and min(shifted) >= 0


def _inventory(m, e, destination, deadline):
    A, B = m.alpha, m.beta
    bn = P.mul(B, P.sub(P.mul(P.deriv(A), B), P.scale(P.mul(P.deriv(B), A), 2)))
    bn1 = P.deriv(bn)
    floor = P.sub(P.scale(A, m.C+1), P.mul(B, B))
    bracket = []
    target = None
    for q in sorted(e.points, key=lambda point: point.interval.mid):
        polynomial = {"N": m.N, "B": m.beta, "H": m.critical_reduced}[q.source]
        iv = sturm.refine(polynomial, q.interval, Q(1, 2**80))
        up = q.kind == "min"
        chosen = None
        for power in range(2, 24):
            scale = 10**power
            # Strict enclosure includes a grid point even when the root is rational.
            left = Q((iv.lo*scale).__floor__(), scale)
            right = Q((iv.hi*scale).__ceil__(), scale)
            if left == iv.lo:
                left -= Q(1, scale)
            if right == iv.hi:
                right += Q(1, scale)
            if bracket and bracket[-1][1] >= left:
                continue
            s = 1 if up else -1
            if (s*P.eval_at(bn, left) < 0 < s*P.eval_at(bn, right)
                    and _sign(affine(bn1, left, right-left), 12) == s):
                chosen = left, right, up
                break
        if chosen is None:
            raise TraceRefused("could not enclose a critical point for Isabelle")
        bracket.append(chosen)
        if q is destination:
            target = chosen[:2]
    if target is None:
        raise TraceRefused("capture minimum missing from the exact inventory")
    size = Q(2)
    outer = max(abs(v) for row in bracket for v in row[:2])
    while size <= outer:
        size *= 2
    while perf_counter() < deadline:
        if (all(_ray_positive(A, s*size, s) and _ray_positive(floor, s*size, s)
                and (_ray_positive(bn, s*size, s) or _ray_positive(P.scale(bn,-1), s*size, s))
                for s in (-1, 1))
                and _sign(affine(floor, -size, 2*size), 12) == 1):
            break
        size *= 2
    else:
        raise TraceRefused("global loss bound did not fit the replay budget")
    cells = []
    last = -size
    for lo, hi, up in bracket:
        if (_sign(affine(A, last, lo-last), 12) != 1
                or _sign(affine(A, lo, hi-lo), 12) != 1
                or not _sign(affine(bn, last, lo-last), 12)):
            raise TraceRefused("inventory gap did not pass exact signs")
        cells.extend((("gap", lo), ("root", hi, up)))
        last = hi
    if _sign(affine(A, last, size-last), 12) != 1 or not _sign(affine(bn,last,size-last),12):
        raise TraceRefused("final inventory gap did not pass exact signs")
    cells.append(("gap", size))
    return -size, cells, target, bracket


def _encode(value):
    if isinstance(value, Q):
        return str(value)
    if isinstance(value, dict):
        return {k: _encode(v) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [_encode(v) for v in value]
    return value


def _patch_candidate(m, field, incoming, regions, deadline, *, handoff_cell=None,
                     launch_witness=None):
    xx, aa = _scout(m, field, incoming, regions, min(deadline, perf_counter()+.34))
    count = len(xx)-1
    start = incoming[0][1]
    ntrials = 0
    last_refusal = "no spectral proposal passed"
    for end in dict.fromkeys((count, 3*count//4, count//2)):
        if end < 4:
            continue
        target = field.sign * Q(xx[end])
        eligible = [region for region in regions if region.lo < target < region.hi]
        if handoff_cell is not None and not eligible:
            continue
        goal = GEOMETRIC_TOLERANCE * max(1.,abs(aa[end]))
        tail_limit = goal / 2
        for n in _DEGREES:
            if perf_counter() >= deadline:
                raise TraceRefused(last_refusal)
            ntrials += 1
            try:
                coeff, error, tail = _fit(field, xx[:end+1], aa[:end+1], n)
                if not isfinite(error) or error > 2*goal or tail > tail_limit:
                    continue
                p = _power_cheb(coeff)
                frames, entry, exit_error, scales = _slices(
                    m.alpha, m.beta, p, start, target, incoming, deadline)
            except (ArithmeticError, ValueError) as exc:
                last_refusal = str(exc)
                continue
            center = P.eval_at(p, Q(1))
            for region in eligible:
                yield p, target, center, frames, entry, exit_error, scales, region, ntrials, count
    if ntrials == 0:
        if handoff_cell is not None:
            raise ChartHandoff(handoff_cell, incoming, count, launch_witness=launch_witness)
        raise TraceRefused(last_refusal)


def multi_chart_reason(m, enumeration, launch_rung, sign, *, attachment=None, destination=None):
    """Suggest starting with chart changes enabled using the original rung.

    The midpoint field and the chord to a candidate minimum are numerical
    hints. A settled attachment can also warn about an intervening saddle.
    The selected tracer still checks the whole rung and every continuation.
    A return value of None suggests trying the single b-chart first.
    """
    if sign not in (-1, 1) or (attachment is not None and attachment.direction != sign):
        raise ValueError("expected the launch branch's b direction")
    a, b = (float((Q(lo) + Q(hi)) / 2) for lo, hi in zip(*launch_rung))
    field = _Field(m.alpha, m.beta, sign)
    try:
        slope, = field.rhs(sign * b, [a])
    except TraceRefused:
        return "b travel at the launch midpoint is nonpositive or unresolved"
    if abs(slope) > _SCOUT_MAX_SLOPE:
        return "launch slope exceeds the b-chart scout limit"

    minimum = attachment.settled_minimum if attachment is not None else None
    point = enumeration.points[minimum] if minimum is not None else destination
    if point is not None:
        reach = sign * (point.b - b)
        if reach <= 0 or abs(point.a - a) > _SCOUT_MAX_SLOPE * reach:
            target = "settled minimum" if minimum is not None else "destination"
            return f"the {target} lies outside the forward b-chart slope cone"
    if minimum is not None:
        lo, hi = sorted((attachment.saddle, minimum))
        if any(p.kind == "saddle" for p in enumeration.points[lo + 1:hi]):
            return "the settled minimum lies beyond an intervening saddle"
    return None


def trace_saddle_connection(m, enumeration, saddle, sign, *, case=None, seconds=2.,
                            attachment=None, tree=None):
    """Trace from a checked saddle block, retrying only a refused entrance.

    The packet records the selected native-checked launch witness and its
    exact exit rung. The residual proof still starts at that recorded rung.
    """
    return trace_connection(m, enumeration, None, sign, case=case, seconds=seconds,
                            attachment=attachment, tree=tree, _saddle=saddle)


def trace_connection(m, enumeration, launch_rung, sign, *, case=None, seconds=2.,
                     attachment=None, tree=None, _saddle=None):
    """Build the exact rung-to-capture packet, optionally using a settled attachment.

    A check and a prebuilt tree must refer to the supplied model and enumeration.
    A settled minimum restricts the capture search. Every packet still proves its
    own entrance, residual tube, and capture with the same exact checks.
    If the guided scout cannot propose an endpoint in the destination's
    capture regions, ChartHandoff carries the checked fence and its exit rung.
    """
    if _native is None or not enumeration.morse or not enumeration.psi_positive:
        raise TraceRefused("the exact native checker and a Morse inventory are required")
    if sign not in (-1, 1):
        raise ValueError("b direction must be ±1")
    if attachment is not None:
        if attachment.direction != sign:
            raise ValueError("the attachment check is for the opposite branch direction")
        if _saddle is not None and (
            not 0 <= attachment.saddle < len(enumeration.points)
            or enumeration.points[attachment.saddle] is not _saddle
        ):
            raise ValueError("the attachment check is for a different saddle")
        if attachment.code in (END_MINUS, END_PLUS):
            raise TraceRefused("the settled attachment escapes the finite plane")
    minimum_index = attachment.settled_minimum if attachment is not None else None
    if minimum_index is not None and not (
        0 <= minimum_index < len(enumeration.points)
        and enumeration.points[minimum_index].kind == "min"
    ):
        raise ValueError("the attachment check does not identify a minimum in this enumeration")
    start = perf_counter()
    deadline = start+seconds
    field = _Field(m.alpha, m.beta, sign)

    def check_entrance(rung):
        cell, incoming = _fence(m, field, rung, deadline)
        bn = P.mul(m.beta, P.sub(P.mul(P.deriv(m.alpha), m.beta),
                                P.scale(P.mul(P.deriv(m.beta), m.alpha),2)))
        if not _sign(affine(bn, sign*cell["x"], sign*cell["h"]), 10):
            raise TraceRefused("entrance fence is not free of critical points")
        return cell, incoming

    witness = None
    if _saddle is None:
        rung = tuple(tuple(map(Q, point)) for point in launch_rung)
        cell, incoming = check_entrance(rung)
    else:
        def offer(rung):
            try:
                return check_entrance(rung)
            except TraceRefused:
                return None

        try:
            witness, (cell, incoming) = launch.first_fence_with_launch_retry(
                m, enumeration, _saddle, sign, offer, available=lambda: perf_counter() < deadline)
        except launch.LaunchRefused as exc:
            raise TraceRefused(str(exc)) from exc
        rung = witness.rung
    if tree is None:
        tree = merge_tree.build(m, enumeration)
    regions = [region for row in reversed(tree.components) for region in row
               if region.bounded and not region.saddles and len(region.minima) == 1
               and (minimum_index is None or region.minima == (minimum_index,))]
    if not regions:
        raise TraceRefused("no bounded one-minimum sublevel component for this trace")
    inventory = {}
    capture_trials = 0
    for candidate in _patch_candidate(m, field, incoming, regions, deadline,
                                      handoff_cell=cell if minimum_index is not None else None,
                                      launch_witness=witness):
        p, target, center, frames, entry, exit_error, scales, region, trials, scout_steps = candidate
        destination = enumeration.points[region.minima[0]]
        capture_trials += 1
        capture = _capture_box(m, region, destination, center, exit_error, target)
        if capture is None:
            continue
        if region.minima[0] not in inventory:
            inventory[region.minima[0]] = _inventory(m, enumeration, destination, deadline)
        lo, cells, minimum, bracket = inventory[region.minima[0]]
        box, level = capture
        if any((l,r) != minimum and r > box[2] and l < box[3] for l,r,_ in bracket):
            continue
        if perf_counter() >= deadline:
            break
        elapsed = perf_counter()-start
        packet = dict(
            id=case, A=m.alpha, B=m.beta, C=m.C, rung=rung, cell=cell, entrance=incoming,
            p=p, exit_b=target, error=entry, exit_error=exit_error,
            frames=frames, scales=scales, inventory_lo=lo, inventory=cells,
            target=minimum, box=box, level=level,
        )
        if witness is not None:
            packet["launch"] = asdict(witness)
        return _encode(packet), dict(trace_seconds=elapsed, patch_degree=len(p)-1,
                 residual_slices=len(frames), patch_trials=trials,
                 scout_steps=scout_steps, capture_trials=capture_trials,
                 candidate_regions=len(regions))
    raise TraceRefused("no checked capture within the hybrid trace budget")
