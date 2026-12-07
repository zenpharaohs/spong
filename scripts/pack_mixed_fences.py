"""Encode fence geometry and proposed wall scales for Isabelle's packed replay."""

from fractions import Fraction
from itertools import zip_longest
from math import lcm


def _add(p, q):
    return tuple(a + b for a, b in zip_longest(p, q, fillvalue=0))


def _scale(p, k):
    return tuple(k * c for c in p)


def _sub(p, q):
    return _add(p, _scale(q, -1))


def _denominator(poly):
    return lcm(*(c.denominator for c in poly))


def _wall_scale(A, B, fence, wall):
    chart = fence.chart
    x = (fence.x, fence.h)
    if chart.weight:
        a0, b0 = chart.origin
        a = _add((a0,), wall)
        b = _add((b0,), _scale(_sub(x, _scale(wall, chart.weight)), chart.sign))
        ax, bx, ay, by = chart.weight, chart.sign, 1, 0
    elif chart.dim:
        a, b = wall, _scale(x, chart.sign)
        ax, bx, ay, by = 0, chart.sign, 1, 0
    else:
        a, b = _scale(x, chart.sign), wall
        ax, bx, ay, by = chart.sign, 0, 0, 1
    # Bound the denominators of the composed field without expanding it.
    # Differentiation preserves the input denominator and cannot raise degree.
    da, db = _denominator(a), _denominator(b)
    field_a = A[0] * db ** A[1]
    field_b = B[0] * db ** B[1]
    fa = lcm(field_b, da * field_a)
    fb = lcm(da * field_b, da ** 2 * field_a)
    fx = lcm(ax.denominator * fa, bx.denominator * fb)
    fy = lcm(ay.denominator * fa, by.denominator * fb)
    return lcm(fence.h.denominator * fy, _denominator(wall) * fx)


def _word(value):
    signed = 2 * value if value >= 0 else -2 * value - 1
    return format(signed, "X")


def _rational(value):
    q = Fraction(value)
    d = q.denominator
    if d & (d - 1) == 0:
        return "D", _word(q.numerator), _word(d.bit_length() - 1)
    return "R", _word(q.numerator), _word(d)


def _geometry(fence, cover):
    chart = fence.chart
    chart_tag = "O" if chart.weight else "B" if chart.dim else "A"
    yield chart_tag
    yield str(chart.sign)
    if chart.weight:
        for value in (chart.weight, *chart.origin):
            yield from _rational(value)
    for value in (fence.x, fence.h):
        yield from _rational(value)
    for wall in (fence.lo, fence.hi):
        yield str(len(wall))
        for value in wall:
            yield from _rational(value)
    yield from _cover_words(cover)
    for point in fence.exit_rung():
        yield from _rational(chart.forward(*point)[1])


def _cover_words(cover):
    if cover is None:
        yield "B"
    else:
        tag, left, right = cover
        yield tag
        yield from _cover_words(left)
        yield from _cover_words(right)


def batch(index, model, fences, covers):
    """Write one batch with geometry and two proposed scales for each fence."""
    A, B = ((_denominator(poly), len(poly)) for poly in (model.alpha, model.beta))

    def words():
        yield str(index)
        yield str(len(fences))
        for fence, cover in zip(fences, covers, strict=True):
            yield from _geometry(fence, cover)
            yield "S"
            yield _word(_wall_scale(A, B, fence, fence.lo))
            yield _word(_wall_scale(A, B, fence, fence.hi))

    return " ".join(words())
