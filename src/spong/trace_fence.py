"""Shared geometry and exact checks for quadratic continuation fences."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import inf, lcm, nextafter, ulp

from . import _poly as P


ORDERS = ("gl4", "gl6", "gl8")
GEOMETRIC_TOLERANCE = 2**-24


def affine(p, start, width):
    """Compose an exact polynomial with start + width * t."""
    result = ()
    for coefficient in reversed(p):
        result = P.add((coefficient,), P.mul((start, width), result))
    return result


def integer_scale(p):
    denominator = lcm(*(value.denominator for value in p))
    return [int(value * denominator) for value in p], denominator


def fence_plan(native, model):
    return native.FencePlan(*integer_scale(model.alpha), *integer_scale(model.beta))


def horner(p, x):
    value = 0.
    for coefficient in reversed(p):
        value = value * x + coefficient
    return value


def snap(value, side):
    """Round a rational toward the indicated side, returning an exact dyadic."""
    rounded = float(value)
    if side * (Q(rounded) - value) < 0:
        rounded = nextafter(rounded, side * inf)
    return Q(rounded)


def midpoint(rung):
    return tuple((left + right) / 2 for left, right in zip(*rung))


def width_squared(rung):
    return sum((left - right)**2 for left, right in zip(*rung))


def controls(p):
    """Quadratic Bernstein coefficients of a power polynomial."""
    p = tuple(p) + (Q(0),) * (3 - len(p))
    return p[0], p[0] + p[1]/2, sum(p)


@dataclass(frozen=True)
class Chart:
    dim: int
    sign: int
    weight: Q = Q(0)
    origin: tuple = (Q(0), Q(0))

    def forward(self, a, b):
        if self.weight:
            da, db = a - self.origin[0], b - self.origin[1]
            return self.weight * da + self.sign * db, da
        return (self.sign * b, a) if self.dim else (self.sign * a, b)

    def inverse(self, x, y):
        if self.weight:
            return self.origin[0] + y, self.origin[1] + self.sign * (x - self.weight*y)
        return (y, self.sign * x) if self.dim else (self.sign * x, y)

    def arc(self, x, y):
        if self.weight:
            return (P.add((self.origin[0],), y),
                    P.add((self.origin[1],), P.scale(P.sub(x, P.scale(y, self.weight)), self.sign)))
        return (y, P.scale(x, self.sign)) if self.dim else (P.scale(x, self.sign), y)


def project_rung(chart, rung, x, h):
    """Map the whole incoming segment into the fence's (t, y) coordinates."""
    (u, v), (uu, vv) = (chart.forward(*point) for point in rung)
    return ((u-x)/h, v), ((uu-x)/h, vv)


def rung_deviation(projected, curve):
    (s, v), (ss, vv) = projected
    return P.sub((v, vv-v), affine(curve, s, ss-s))


def encloses_rung(projected, lo, hi, sign):
    """Check strict lower and upper wall separation along the whole segment."""
    (s, v), (ss, vv) = projected
    edge = (v, vv-v)
    return (sign(P.sub(edge, affine(lo, s, ss-s))) == 1
            and sign(P.sub(affine(hi, s, ss-s), edge)) == 1)


@dataclass(frozen=True)
class Fence:
    chart: Chart
    x: Q
    h: Q
    lo: tuple
    hi: tuple

    @classmethod
    def with_offsets(cls, chart, x, h, curve, lower, upper):
        return cls(chart, x, h, P.add(curve, lower), P.add(curve, upper))

    def section(self, t):
        return P.eval_at(self.lo, t), P.eval_at(self.hi, t)

    def exit_rung(self):
        return tuple(self.chart.inverse(self.x + self.h, snap(sum(wall), side))
                     for wall, side in ((self.lo, -1), (self.hi, 1)))

    def wall_signs_match(self, arc, forms, lower, upper):
        x = (self.x, self.h)
        return (tuple(arc(*self.chart.arc(x, self.lo), forms)) == lower
                and tuple(arc(*self.chart.arc(x, self.hi), forms)) == upper)


def symmetric_fence(chart, x, h, curve, width, end_width):
    offset = (width, end_width - width)
    return Fence.with_offsets(chart, x, h, curve, P.scale(offset, -1), offset)


def axis_charts(velocity, previous):
    dims = sorted((0, 1), key=lambda dim: abs(velocity[dim]), reverse=True)
    if previous is not None:
        prior = previous.chart.dim
        if abs(velocity[prior])*1.4 >= abs(velocity[1-prior]):
            dims = (prior, 1-prior)
    return (Chart(dim, 1 if velocity[dim] > 0 else -1) for dim in dims)


def axis_entrance(chart, rung):
    (x0, y0), (x1, y1) = (chart.forward(*point) for point in rung)
    start, end = sorted((x0, x1))
    return start, end-start, abs(y1-y0)


def initial_axis_step(start, span, uncertainty):
    return max(4*span, uncertainty/4, max(abs(start), Q(1))/4096)


def axis_step_floor(start, span):
    return max(2*span, 4*Q(ulp(float(start))))


def propose_fence(rung, chart, x, y, h, field, checks, budget, fit, travel=None):
    """Try each Gauss order while charging the tracer's proposal budget."""
    for method in ORDERS:
        if not budget.available():
            return None
        budget.proposals += 1
        try:
            curve = field.proposal(chart, x, y, h, method)
            fence = fit(rung, chart, x, h, curve, field, checks, travel)
        except (ArithmeticError, ValueError):
            continue
        if fence is not None:
            return fence
    return None
