"""Encode fence geometry and exact wall polynomials for Isabelle's packed replay."""

from fractions import Fraction
from itertools import zip_longest

from spong import _poly, trace_fence


def _add(p, q):
    return tuple(a + b for a, b in zip_longest(p, q, fillvalue=0))


def _scale(p, k):
    return tuple(k * c for c in p)


def _sub(p, q):
    return _add(p, _scale(q, -1))


def _mul(p, q):
    if not p or not q:
        return ()
    product = _poly.mul(p, q)
    # The HOL checker compares coefficient lists, including trailing zeros.
    return product + (0,) * (len(p) + len(q) - 1 - len(product))


def _compose(p, q):
    result = ()
    for coefficient in reversed(p):
        result = _add((coefficient,), _mul(q, result))
    return result


def _derivative(p):
    return tuple(i * c for i, c in enumerate(p) if i) + (0,) * bool(p)


def _wall_polynomial(A, B, dA, dB, fence, wall, side):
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
    fa = _sub(_scale(_compose(B, b), 2), _scale(_mul(a, _compose(A, b)), 2))
    fb = _sub(_scale(_mul(a, _compose(dB, b)), 2), _mul(_mul(a, a), _compose(dA, b)))
    fx = _add(_scale(fa, ax), _scale(fb, bx))
    fy = _add(_scale(fa, ay), _scale(fb, by))
    return _scale(_sub(_scale(fy, fence.h), _mul(_derivative(wall), fx)), side)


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
    """Write one numbered batch with a geometry record and two wall witnesses per fence."""
    A, B = model.alpha, model.beta
    dA, dB = _derivative(A), _derivative(B)

    def words():
        yield str(index)
        yield str(len(fences))
        for fence, cover in zip(fences, covers, strict=True):
            yield from _geometry(fence, cover)
            for wall, side in ((fence.lo, 1), (fence.hi, -1)):
                p = _wall_polynomial(A, B, dA, dB, fence, wall, side)
                coefficients, scale = trace_fence.integer_scale(p)
                yield _word(scale)
                yield str(len(coefficients))
                yield from map(_word, coefficients)

    return " ".join(words())
