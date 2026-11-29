"""Check the common-scale implementation against rational travel polynomials."""

from fractions import Fraction as Q
from unittest import TestCase, skipUnless

from spong import _poly as poly
from spong import oblique


def _reference_positive(A, B, a_weight, b_sign, a_lo, a_hi, b_lo, b_hi):
    def restrict(coefficients):
        result = ()
        for coefficient in reversed(coefficients):
            result = poly.add((coefficient,), poly.mul((b_lo, b_hi - b_lo), result))
        return result

    const = restrict(poly.scale(B, 2 * a_weight))
    linear = restrict(
        poly.sub(poly.scale(poly.deriv(B), 2 * b_sign), poly.scale(A, 2 * a_weight))
    )
    quadratic = restrict(poly.scale(poly.deriv(A), -b_sign))
    return all(
        oblique._native.polynomial_sign_unit(
            poly.add(const, poly.add(poly.scale(linear, a), poly.scale(quadratic, aa))), 4
        ) == 1
        for a, aa in (
            (a_lo, a_lo**2),
            ((a_lo + a_hi) / 2, a_lo * a_hi),
            (a_hi, a_hi**2),
        )
    )


@skipUnless(
    hasattr(oblique._native, "polynomial_sign_unit"), "the native exact checker is required"
)
class TestObliqueTravelPlan(TestCase):
    def test_common_scale_matches_exact_reference(self):
        A = (Q(4, 3), Q(-1, 5), Q(2, 7))
        B = (Q(5, 3), Q(-7, 11), Q(1, 13), Q(1, 19))
        boxes = (
            (Q(-2, 3), Q(-1, 7), Q(-5, 11), Q(3, 13)),
            (Q(2, 9), Q(4, 7), Q(-5, 11), Q(3, 13)),
            (Q(11, 12), Q(11, 12), Q(7, 3), Q(7, 3)),
        )
        verdicts = set()
        for a_weight in (Q(-5, 9), Q(0), Q(3, 8)):
            for b_sign in (-1, 1):
                plan = oblique.ObliqueTravelPlan(A, B, a_weight, b_sign)
                for box in boxes:
                    with self.subTest(a_weight=a_weight, b_sign=b_sign, box=box):
                        expected = _reference_positive(A, B, a_weight, b_sign, *box)
                        verdicts.add(expected)
                        self.assertEqual(plan.positive_box(*box), expected)
        self.assertEqual(verdicts, {False, True})

    def test_strict_sign_and_ordered_box(self):
        plan = oblique.ObliqueTravelPlan((Q(1),), (Q(2),), Q(1), 1)
        self.assertTrue(plan.positive_box(0, 1, 0, 0))
        self.assertFalse(plan.positive_box(0, 2, 0, 0))
        with self.assertRaisesRegex(ValueError, "bounds must be ordered"):
            plan.positive_box(1, 0, 0, 0)
        with self.assertRaisesRegex(ValueError, "b_sign"):
            oblique.ObliqueTravelPlan((), (), Q(1), 0)
