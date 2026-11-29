"""Exact certification and fallback selection for a saddle launch block."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from types import SimpleNamespace

import numpy as np

from . import sturm
from .trace_fence import fence_plan, width_squared

try:
    from . import _native
except ImportError:
    _native = None


THETA_MAX = 0.5     # the exit window is at most 4*THETA_MAX block half-lengths wide


# ----------------------------------------------------------------- block --- #

def eigen(h11: float, h12: float, h22: float):
    """Eigenvalues and unit eigenvectors of a symmetric 2x2 matrix, lower
    eigenvalue first.  The eigenvalue of larger modulus is formed without
    cancellation and the other is the determinant over it, the determinant
    being taken exactly: at a stiff saddle the two differ by many orders."""
    mean, diff = 0.5*(h11 + h22), 0.5*(h11 - h22)
    big = mean + math.copysign(math.hypot(diff, h12), mean)
    if big == 0.0:
        return 0.0, 0.0, (1.0, 0.0), (0.0, 1.0)
    det = float(Fraction(h11)*Fraction(h22) - Fraction(h12)**2)
    small = det/big
    v = (h12, big - h11) if abs(big - h11) > abs(big - h22) else (big - h22, h12)
    n = math.hypot(*v)
    v = (v[0]/n, v[1]/n) if n > 0.0 else (1.0, 0.0)       # eigenvector of big
    w = (-v[1], v[0])
    return (small, big, w, v) if small <= big else (big, small, v, w)


class Block:
    """A proposed launch block.  Everything here is binary64 and decides
    nothing; ``verdict`` asks the backend, which takes the same binary64
    values exactly."""

    def __init__(self, fld, center, e_s, kappa: float, rho_u: float, ratio: float):
        self.fld = fld
        c = np.asarray(center, float)
        es = np.asarray(e_s, float)
        eu = np.array([-es[1], es[0]])
        rho_s = ratio*rho_u
        # binary64 corners, in order: exit+ = 0->1, side = 1->2, exit- = 2->3, side = 3->0
        self.corners = [c + rho_u*eu - rho_s*es, c + rho_u*eu + rho_s*es,
                        c - rho_u*eu + rho_s*es, c - rho_u*eu - rho_s*es]
        self.es = (float(es[0]), float(es[1]))
        self.eu = (-self.es[1], self.es[0])              # the quarter turn
        self.kappa = float(kappa)
        self.rho_u, self.rho_s = rho_u, rho_s

    def verdict(self, b_lo: Fraction, b_hi: Fraction, c: float, max_pieces: int = 6000) -> dict:
        """(C1)-(C4) and convexity, decided exactly by the backend
        (spong_fence_plan_launch_block) in the order convex, saddle inside,
        edges, cone; it stops at the first condition that is not shown."""
        return self.fld.plan.launch_block(
            [float(x) for q in self.corners for x in q],
            self.es[0], self.es[1], self.kappa, float(c), b_lo, b_hi, max_pieces)

    def cone_plausible(self, c: float, n: int = 6) -> bool:
        """A binary64 look at (C2) on a grid, so that the exact test is
        spent only on blocks that have a chance.  Decides nothing.  The
        Hessian is put into the basis (e_s, e_u) with exact arithmetic on
        its binary64 entries: at a stiff saddle g_uu is smaller than they
        are by many orders."""
        k2 = self.kappa*self.kappa
        (s0, s1), (u0, u1) = ((Fraction(x), Fraction(y)) for x, y in (self.es, self.eu))
        c0, c1, c3 = self.corners[0], self.corners[1], self.corners[3]
        for i in range(n + 1):
            for j in range(n + 1):
                z = c0 + (i/n)*(c1 - c0) + (j/n)*(c3 - c0)
                h11, h12, h22 = (Fraction(float(x)) for x in
                                 self.fld.kernel.hessian(float(z[0]), float(z[1])))
                gss = float(h11*(s0*s0) + h12*(2*s0*s1) + h22*(s1*s1))
                gsu = float(h11*(s0*u0) + h12*(s0*u1 + s1*u0) + h22*(s1*u1))
                guu = float(h11*(u0*u0) + h12*(2*u0*u1) + h22*(u1*u1))
                t11, t22, t12 = 2.0*gss - c, -2.0*k2*guu - c, (1.0 - k2)*gsu
                if not (t11 > 0.0 and t22 > 0.0 and t11*t22 - t12*t12 > 0.0):
                    return False
        return True


def saddle_interval(m, q):
    """The saddle's b, enclosed by Sturm refinement (in the backend) of the
    enumeration's own isolating interval."""
    poly = {"B": m.beta, "N": m.N, "H": m.critical_reduced}[q.source]
    iv = sturm.refine(poly, q.interval, Fraction(1, 2**90))
    return Fraction(iv.lo), Fraction(iv.hi)


def find_block(m, fld, q, others, kappa: float, halvings: int = 48, *, available=lambda: True):
    """The largest block of a halving sequence that passes (C1)-(C4)."""
    # a saddle at a root of B has a = 0 exactly
    center = (0.0 if q.source == "B" else float(q.a), float(q.b))
    h11, h12, h22 = (float(x) for x in fld.kernel.hessian(*center))
    lam_u, lam_s, e_u, e_s = eigen(h11, h12, h22)
    if not (lam_u < 0.0 < lam_s):
        return {"ok": False, "why": "not a saddle in binary64"}
    b_lo, b_hi = saddle_interval(m, q)
    # half-opening of the cone in position; where the saddle repels much
    # faster than it attracts, kappa is cut so that the block is no wider
    # than it is long
    theta = kappa*abs(lam_u)/lam_s
    if theta > THETA_MAX:
        kappa *= THETA_MAX/theta
        theta = THETA_MAX
    c = min(lam_s, kappa*kappa*abs(lam_u))      # half the smaller eigenvalue of S at the saddle
    reach = min((math.hypot(float(o.a) - center[0], float(o.b) - center[1]) for o in others),
                default=1.0)
    rho = 0.25*reach
    tried = 0
    for _ in range(halvings):
        if not available():
            return {"ok": False, "why": "launch budget exhausted"}
        tried += 1
        blk = Block(fld, center, e_s, kappa, rho, 2.0*theta)
        rho *= 0.5
        if not blk.cone_plausible(c):
            continue
        v = blk.verdict(b_lo, b_hi, c)
        if not (v["orientation"] and v["saddle_inside"] and all(v["side"])
                and all(v["exit"]) and v["cone"]):
            continue
        return {"ok": True, "block": blk, "rho_u": blk.rho_u, "rho_s": blk.rho_s,
                "kappa": kappa, "c": c, "boxes": v["pieces"], "tried": tried,
                "lambda_u": lam_u, "lambda_s": lam_s, "speed2_max": v["speed2_bound"],
                "window": 2.0*blk.rho_s, "reach": reach}
    return {"ok": False, "why": "no block in the halving sequence", "tried": tried}


class LaunchRefused(ArithmeticError):
    """No checked launch with an accepted first fence was found."""


@dataclass(frozen=True)
class CheckedLaunch:
    """Exact input to the native block check, plus the selected exit segment."""

    corners: tuple[tuple[Fraction, Fraction], ...]
    stable_axis: tuple[Fraction, Fraction]
    kappa: Fraction
    cone_bound: Fraction
    saddle_interval: tuple[Fraction, Fraction]
    rung: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]
    direction: int
    narrowed: bool


def _field(m):
    if not hasattr(_native, "FencePlan") or getattr(m, "_native_kernel", None) is None:
        raise LaunchRefused("a native exact checker is required for the saddle launch")

    return SimpleNamespace(kernel=m._native_kernel, plan=fence_plan(_native, m))


def _checked_launch(block, interval, cone_bound, sign, narrowed):
    if block.eu[1] == 0:
        raise LaunchRefused("the saddle's unstable direction has zero b component")
    corners = tuple(tuple(map(Fraction, point)) for point in block.corners)
    i = 0 if sign * block.eu[1] > 0 else 2
    return CheckedLaunch(
        corners, tuple(map(Fraction, block.es)), Fraction(block.kappa),
        Fraction(cone_bound), interval, (corners[i], corners[i + 1]), sign, narrowed,
    )


def first_fence_with_launch_retry(m, enumeration, saddle, sign, first_fence, *,
                                  available=lambda: True, on_original_refusal=None,
                                  expected_rung=None):
    """Try a full first-fence check, then try smaller checked launch blocks.

    `first_fence(rung)` returns evidence for the whole rung or `None` on an
    entrance refusal. Once it accepts, later continuation failures belong to
    that tracer. A fallback starts from a separately checked block at the same
    saddle and in the same direction. Return its witness with the fence evidence.
    An optional callback may supply continuation evidence from the original
    checked launch before any smaller block is tried.
    When supplied, `expected_rung` must match that original checked launch.
    """
    if sign not in (-1, 1):
        raise ValueError("b direction must be ±1")
    if not any(point is saddle for point in enumeration.saddles):
        raise ValueError("launch saddle must belong to the given enumeration")
    if not available():
        raise LaunchRefused("launch budget exhausted")
    field = _field(m)
    others = [point for point in enumeration.points if point is not saddle]
    original = find_block(m, field, saddle, others, .5, available=available)
    if not original["ok"]:
        raise LaunchRefused(original["why"])
    interval = saddle_interval(m, saddle)
    witness = _checked_launch(original["block"], interval, original["c"], sign, False)
    if expected_rung is not None and witness.rung != expected_rung:
        raise LaunchRefused("the checked original launch rung differs from the supplied rung")
    if available():
        evidence = first_fence(witness.rung)
        if evidence is None and on_original_refusal is not None and available():
            evidence = on_original_refusal(witness)
        if evidence is not None:
            return witness, evidence

    if not available():
        raise LaunchRefused("launch budget exhausted")
    narrow = find_block(m, field, saddle, others, .125, available=available)
    if not narrow["ok"]:
        raise LaunchRefused(narrow["why"])
    base = narrow["block"]
    center = np.mean(base.corners, axis=0)
    ratio = base.rho_s / base.rho_u
    original_width_squared = width_squared(witness.rung)
    for scale in (1 / 8, 1 / 64, 1 / 512):
        if not available():
            break
        block = Block(field, center, base.es, base.kappa, base.rho_u * scale, ratio)
        verdict = block.verdict(*interval, narrow["c"])
        if not (verdict["orientation"] and verdict["saddle_inside"] and verdict["cone"]
                and all(verdict["side"]) and all(verdict["exit"])):
            continue
        witness = _checked_launch(block, interval, narrow["c"], sign, True)
        if width_squared(witness.rung) >= original_width_squared:
            continue
        if available():
            evidence = first_fence(witness.rung)
            if evidence is not None:
                return witness, evidence
    raise LaunchRefused("no checked launch block yielded an accepted first fence")
