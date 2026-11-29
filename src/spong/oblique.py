"""Exact travel-box checks for oblique charts of the descent field."""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache, partial
from math import lcm

from . import _poly as poly

try:
    from . import _native
except ImportError:
    _native = None


Rational = Fraction | int


def _integer_columns(
    coefficients: tuple[tuple[int, ...], ...], b_lo: Rational, b_hi: Rational
) -> tuple[tuple[int, ...], ...]:
    """Compose the coefficient rows with the b interval at one positive scale."""
    denominator = lcm(b_lo.denominator, b_hi.denominator)
    start = b_lo.numerator * (denominator // b_lo.denominator)
    width = b_hi.numerator * (denominator // b_hi.denominator) - start
    powers = [1]
    for _ in range(len(coefficients[0]) - 1):
        powers.append(powers[-1] * denominator)

    rows = []
    for coefficients_in_b in coefficients:
        row = [coefficients_in_b[-1]]
        for coefficient, power in zip(reversed(coefficients_in_b[:-1]), powers[1:]):
            row = [
                start * row[0] + coefficient * power,
                *(start * right + width * left for left, right in zip(row, row[1:])),
                width * row[-1],
            ]
        rows.append(row)
    return tuple(zip(*rows))


class ObliqueTravelPlan:
    """Check positive travel along a_weight * a + b_sign * b.

    The model's descent field is (2(B - a*A), a(2*B' - a*A')). The
    travel component is quadratic in a. On each physical box, certify all
    three a-Bernstein coefficients as strictly positive polynomials in b.
    Clearing positive denominators changes neither their signs nor the
    depth-4 sign test used to establish them.

    Keep one plan per chart direction to reuse exact b-interval compositions.
    """

    def __init__(
        self, A: poly.Poly, B: poly.Poly, a_weight: Rational, b_sign: int
    ) -> None:
        if b_sign not in (-1, 1):
            raise ValueError("b_sign must be ±1")
        if _native is None or not hasattr(_native, "polynomial_sign_unit"):
            raise RuntimeError("oblique travel checks require the native exact sign checker")

        rows = (
            poly.scale(B, 2 * a_weight),
            poly.sub(poly.scale(poly.deriv(B), 2 * b_sign), poly.scale(A, 2 * a_weight)),
            poly.scale(poly.deriv(A), -b_sign),
        )
        denominator = lcm(*(c.denominator for row in rows for c in row))
        size = max(1, max(map(len, rows)))
        integers = tuple(
            tuple(c.numerator * (denominator // c.denominator) for c in row)
            + (0,) * (size - len(row))
            for row in rows
        )
        self._columns = lru_cache(maxsize=256)(partial(_integer_columns, integers))

    def positive_box(
        self, a_lo: Rational, a_hi: Rational, b_lo: Rational, b_hi: Rational
    ) -> bool:
        """Certify strict forward travel on the entire closed physical box."""
        if a_lo > a_hi or b_lo > b_hi:
            raise ValueError("oblique travel box bounds must be ordered")

        columns = self._columns(b_lo, b_hi)
        denominator = lcm(a_lo.denominator, a_hi.denominator)
        left = a_lo.numerator * (denominator // a_lo.denominator)
        right = a_hi.numerator * (denominator // a_hi.denominator)
        twice_square = 2 * denominator**2
        for linear, quadratic in (
            (2 * left * denominator, 2 * left**2),
            ((left + right) * denominator, 2 * left * right),
            (2 * right * denominator, 2 * right**2),
        ):
            polynomial = tuple(
                twice_square * constant + linear * slope + quadratic * curvature
                for constant, slope, curvature in columns
            )
            if _native.polynomial_sign_unit(polynomial, 4) != 1:
                return False
        return True
