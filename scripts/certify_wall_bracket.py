"""Replay an exact bracket for the nonnearest saddle connection.

The proof uses dyadic interval arithmetic, local graph fences and scalar
interval Taylor transport. In x = Lambda*a coordinates the loss fibre is
fixed and dx/db = Lambda**2 F/G, with F = -L_x and G = -L_b for the base loss.
The two checked shots use the same half-branches and midpoint loss fibre
as wall_shoot. A fixed b section on their common domain avoids projecting
the fine interval enclosures onto the fibre.
"""

import argparse
import json
from fractions import Fraction

from spong import model, sturm, zoo

BITS = 176
UNIT = 1 << BITS
# Square roots of Lambda were recorded by the original rheostat search.
# Both brackets below are in Lambda. The graph equation uses mu = Lambda**2.
ORIGINAL = (Fraction("1.475703073395315")**2, Fraction("1.475709849810721")**2)
REFINED = ("2.17770956395481599331603", "2.17770956395481599331605")


def _base_model():
    case = zoo.get(zoo.NONNEAREST_SADDLE_CONNECTION.base_case)
    moments = zoo.moments_for(case, 2 * max(len(case.f), len(case.g)) - 1)
    return model.build(case.f, case.g, moments)


def _saddle_intervals(m):
    inventory = sturm.enumerate_critical_points(m)
    if not (inventory.psi_positive and inventory.morse):
        raise ArithmeticError("positive A and a Morse inventory are required")
    roots = []
    for source, lo, hi in (("B", "-0.478", "-0.476"), ("N", "0.640", "0.641")):
        points = [p for p in inventory.saddles if p.source == source
                  and Fraction(lo) < p.interval.lo <= p.interval.hi < Fraction(hi)]
        if len(points) != 1:
            raise ArithmeticError("could not certify the selected saddle")
        roots.append(sturm.refine(m.beta if source == "B" else m.N, points[0].interval,
                                  Fraction(1, 10**70)))
    return roots


def _wall_inputs(refined):
    lower, upper = map(Fraction, refined)
    if not ORIGINAL[0] < lower < upper < ORIGINAL[1]:
        raise ValueError("the refined endpoints must be inside the original bracket")
    m = _base_model()
    roots = tuple(edge for root in _saddle_intervals(m) for edge in (root.lo, root.hi))
    return m, roots, (lower, upper)


def certify_wall(refined=REFINED):
    """Check the uniform comparison hypotheses and both refined endpoint signs.

    For the positive slope k at each saddle, implicit differentiation of
    G_x*k**2 + (G_b - mu*F_x)*k - mu*F_b = 0 gives dk/dmu > 0.
    Its numerator F_x*k + F_b and its denominator have the same sign:
    positive at launch and negative at the target. Those are the checked
    launch signs. Scalar comparison with positive F/G then makes the
    unstable graph increase in mu and the stable graph decrease in mu.
    Also bound the oriented state derivative from above and the magnitude
    of F/G through the common section for the shot continuity theorem.
    Both graphs cross the original midpoint loss section on their common
    slab. Equality on either section is equivalent by uniqueness.
    """
    from spong import _native

    refined = tuple(refined)
    m, roots, (lower, upper) = _wall_inputs(refined)
    evidence = _native.wall_bracket(m.alpha, m.beta, m.C, roots, ORIGINAL, (lower, upper))
    return {"original_bracket": list(map(str, ORIGINAL)),
            "refined_bracket": list(map(str, refined)),
            "width": str(upper - lower),
            **evidence}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lower", default=REFINED[0], help="exact lower endpoint in Lambda")
    parser.add_argument("--upper", default=REFINED[1], help="exact upper endpoint in Lambda")
    args = parser.parse_args()
    print(json.dumps(certify_wall((args.lower, args.upper)), indent=2))


if __name__ == "__main__":
    main()
