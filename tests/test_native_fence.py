"""Qualification gates for the exact fence tests (spong/spong_fence.h).

The reference below is the Fraction implementation the fan-ladder script
used before these decisions moved into the backend.  The backend has to
return the same answer on every input: the strict sign, "no strict sign"
(0), and "undecided at this depth" (None) alike.
"""

from fractions import Fraction
from math import comb, gcd
import random

import pytest

from spong import _native
from spong import _poly as P
from spong import model


# ----------------------------------------------------------- reference --- #

def _bernstein(c):
    n = len(c) - 1
    return [sum(Fraction(comb(j, k), comb(n, k))*c[k] for k in range(j + 1))
            for j in range(n + 1)]


def _split(b):
    left, right, row = [b[0]], [b[-1]], list(b)
    while len(row) > 1:
        row = [(row[i] + row[i + 1])/2 for i in range(len(row) - 1)]
        left.append(row[0])
        right.append(row[-1])
    return left, right[::-1]


def _python_sign_on_unit(c, depth=10):
    c = [Fraction(x) for x in c]
    while c and c[-1] == 0:
        c.pop()
    if not c:
        return 0
    stack, sign = [(_bernstein(c), 0)], 0
    while stack:
        b, d = stack.pop()
        if all(x > 0 for x in b):
            s = 1
        elif all(x < 0 for x in b):
            s = -1
        else:
            e0, e1 = b[0], b[-1]
            if e0 == 0 or e1 == 0 or (e0 > 0) != (e1 > 0):
                return 0
            if d >= depth:
                return None
            left, right = _split(b)
            stack.append((left, d + 1))
            stack.append((right, d + 1))
            continue
        if sign and s != sign:
            return 0
        sign = s
    return sign


def _compose(poly, inner):
    out = P.poly([0])
    for c in reversed(poly):
        out = P.add(P.mul(out, inner), P.poly([c]))
    return out


def _python_field(A, B, pa, pb):
    """Fa = 2B - 2aA and Fb = 2aB' - a^2 A' along the arc, as polynomials."""
    pa, pb = P.poly(pa), P.poly(pb)
    Ac, Bc = _compose(A, pb), _compose(B, pb)
    Apc, Bpc = _compose(P.deriv(A), pb), _compose(P.deriv(B), pb)
    two = Fraction(2)
    Fa = P.sub(P.scale(Bc, two), P.scale(P.mul(pa, Ac), two))
    Fb = P.sub(P.scale(P.mul(pa, Bpc), two), P.mul(P.mul(pa, pa), Apc))
    return pa, pb, Fa, Fb


def _python_form(A, B, pa, pb, form):
    pa, pb, Fa, Fb = _python_field(A, B, pa, pb)
    da, db = P.deriv(pa), P.deriv(pb)
    if form[0] == "cross":
        return P.sub(P.mul(da, Fb), P.mul(db, Fa))
    if form[0] == "dot":
        return P.add(P.mul(da, Fa), P.mul(db, Fb))
    w0, w1 = Fraction(form[1]), Fraction(form[2])
    x = P.add(P.scale(Fa, w0), P.scale(Fb, w1))
    if form[0] == "linear":
        return x
    y = P.sub(P.scale(Fb, w0), P.scale(Fa, w1))
    return P.sub(P.mul(x, x), P.scale(P.mul(y, y), Fraction(form[3])))


def _hermite(p0, m0, p1, m1):
    return [[p0[i], m0[i], -3*p0[i] - 2*m0[i] + 3*p1[i] - m1[i],
             2*p0[i] + m0[i] - 2*p1[i] + m1[i]] for i in (0, 1)]


def _integers(poly):
    den = 1
    for c in poly:
        den = den*c.denominator//gcd(den, c.denominator)
    return [int(c*den) for c in poly], den


def _plan(A, B):
    return _native.FencePlan(*_integers(A), *_integers(B))


def _rational(rng, scale=9, den=6):
    return Fraction(rng.randint(-scale, scale), rng.randint(1, den))


# ------------------------------------------------- one polynomial on [0,1] --- #

def test_polynomial_sign_known_cases():
    sign = _native.polynomial_sign_unit
    assert sign([1, 2, 3]) == 1
    assert sign([-1, 0, 0]) == -1
    assert sign([]) == 0 and sign([0, 0]) == 0
    assert sign([Fraction(-1, 4), 1]) == 0            # a root inside
    assert sign([0, 1]) == 0                          # a root at an end
    assert sign([1, -4, 4]) == 0                      # (1 - 2x)^2 touches zero
    assert sign([1 + Fraction(1, 10**6), -4, 4]) == 1  # needs halving
    assert sign([1 + Fraction(1, 10**6), -4, 4], 0) is None
    # (1 - 3x)^2 + 1e-30: the minimum is not at a dyadic point
    assert sign([1 + Fraction(1, 10**30), -6, 9], 10) is None
    assert sign([1 + Fraction(1, 10**30), -6, 9], 60) == 1


def test_polynomial_sign_matches_reference():
    rng = random.Random(20261122)
    seen = {1: 0, -1: 0, 0: 0, None: 0}
    for trial in range(1500):
        kind = trial % 5
        if kind == 0:                     # anything
            c = [_rational(rng) for _ in range(rng.randint(1, 9))]
        elif kind == 1:                   # positive with a shallow minimum
            r = Fraction(rng.randint(1, 63), 64)
            eps = Fraction(1, 10**rng.randint(1, 12))
            c = P.add(P.mul(P.poly([-r, 1]), P.poly([-r, 1])), P.poly([eps]))
            if rng.random() < 0.5:
                c = P.scale(c, Fraction(-3, 7))
        elif kind == 2:                   # roots at chosen rationals
            c = P.poly([1])
            for _ in range(rng.randint(1, 4)):
                c = P.mul(c, P.poly([-Fraction(rng.randint(-8, 24), 16), 1]))
        elif kind == 3:                   # high degree, no root in [0, 1]
            c = P.poly([1])
            for _ in range(rng.randint(3, 12)):
                c = P.mul(c, P.poly([Fraction(rng.randint(1, 9), 4), _rational(rng, 2, 3)**2]))
        else:                             # two shallow minima
            c = P.poly([Fraction(1, 10**rng.randint(2, 9))])
            for _ in range(2):
                r = Fraction(rng.randint(1, 31), 32)
                c = P.add(P.mul(c, P.poly([1])), P.mul(P.poly([-r, 1]), P.poly([-r, 1])))
        depth = rng.choice((0, 1, 3, 10))
        got = _native.polynomial_sign_unit(list(c), depth)
        assert got == _python_sign_on_unit(c, depth), (list(c), depth)
        seen[got] += 1
    assert all(seen.values()), seen       # every kind of answer was exercised


# ------------------------------------------------------ forms along arcs --- #

def test_arc_forms_known_case():
    # A = 1 + b^2, B = b, along a = 1, b = s:
    #   Fa = -2 (s^2 - s + 1) < 0,   Fb = 2 - 2 s >= 0 with a zero at s = 1
    plan = _plan(P.poly([1, 0, 1]), P.poly([0, 1]))
    forms = [("cross",), ("dot",), ("linear", 1, 0), ("linear", 0, 1),
             ("cone", 1, 0, Fraction(1, 4)), ("cone", 0, 1, 2), ("cone", 0, 1, 1)]
    # the last one, Fb^2 - Fa^2, vanishes at s = 0
    assert plan.arc([1], [0, 1], forms) == [1, 0, -1, 0, 1, -1, 0]
    assert plan.hermite(1.0, 0.0, 0.0, 1.0, 1.0, 1.0, 0.0, 1.0) == (1, 0)
    stats = plan.stats()
    assert stats["tests"] == 9 and stats["unresolved"] == 0
    assert stats["peak_coefficient_bits"] > 0


def test_arc_forms_match_reference():
    rng = random.Random(7)
    seen = {1: 0, -1: 0, 0: 0, None: 0}
    for trial in range(250):
        A = P.poly([_rational(rng) for _ in range(rng.randint(1, 6))] + [Fraction(rng.randint(1, 5), 3)])
        B = P.poly([_rational(rng) for _ in range(rng.randint(1, 4))])
        if not B:
            B = P.poly([1])
        plan = _plan(A, B)
        for _ in range(3):
            pa = [_rational(rng, 6, 5) for _ in range(rng.randint(1, 4))]
            pb = [_rational(rng, 6, 5) for _ in range(rng.randint(1, 4))]
            forms = [("cross",), ("dot",),
                     ("linear", _rational(rng), _rational(rng)),
                     ("cone", _rational(rng), _rational(rng), Fraction(rng.randint(0, 9), rng.randint(1, 5)))]
            depth = rng.choice((0, 2, 10))
            got = plan.arc(pa, pb, forms, depth)
            want = [_python_sign_on_unit(_python_form(A, B, pa, pb, f), depth) for f in forms]
            assert got == want, (A, B, pa, pb, forms, depth)
            for g in got:
                seen[g] += 1
    assert seen[1] and seen[-1] and seen[0], seen


def test_hermite_matches_reference_on_wall_arcs():
    """Arcs of the kind an integration fan makes: nodes on an orbit of the
    model's own stepper, tangents along the field turned by a small angle."""
    m = model.build([1, 1, 1], [1, 1, 1], model.moments_uniform01(5))
    A, B = P.poly(m.alpha), P.poly(m.beta)
    plan = _plan(A, B)
    kernel = m._native_kernel
    rng = random.Random(11)
    seen = {1: 0, -1: 0, 0: 0, None: 0}
    made = 0
    while made < 150:
        a, b = rng.uniform(-2.0, 2.0), rng.uniform(-2.0, 3.0)
        ga, gb = kernel.gradient(a, b)
        g2 = ga*ga + gb*gb
        if not g2 > 1e-6:
            continue
        try:
            a1, b1 = kernel.potential_step(a, b, -rng.choice((1e-4, 1e-2))*g2, 6)
        except Exception:
            continue
        if not (a1 == a1 and b1 == b1 and abs(a1) < 1e6 and abs(b1) < 1e6):
            continue
        eps = rng.choice((0.0, 1e-8, -1e-8, 1e-5, -1e-5, 1e-2, -1e-2))
        # the far node is moved off the orbit by eps times the length, as
        # the ladder does, so that the wall is opened along its whole length
        chord = ((a1 - a)**2 + (b1 - b)**2)**0.5
        fa, fb = (-v for v in kernel.gradient(a1, b1))
        n = (fa*fa + fb*fb)**0.5
        a1, b1 = a1 + eps*chord*fb/n, b1 - eps*chord*fa/n
        chord = ((a1 - a)**2 + (b1 - b)**2)**0.5
        data = []
        for x, y in ((a, b), (a1, b1)):
            fa, fb = (-v for v in kernel.gradient(x, y))
            n = (fa*fa + fb*fb)**0.5
            data.append(((x, y), (chord*(fa/n + eps*fb/n), chord*(fb/n - eps*fa/n))))
        (p0, m0), (p1, m1) = data
        exact = [tuple(Fraction(v) for v in pair) for pair in (p0, m0, p1, m1)]
        pa, pb = _hermite(*exact)
        want = tuple(_python_sign_on_unit(_python_form(A, B, pa, pb, (f,))) for f in ("cross", "dot"))
        got = plan.hermite(p0[0], p0[1], m0[0], m0[1], p1[0], p1[1], m1[0], m1[1])
        assert got == want, (p0, m0, p1, m1)
        assert plan.arc(pa, pb, [("cross",), ("dot",)]) == list(want)
        seen[got[0]] += 1
        made += 1
    assert seen[1] and seen[-1], seen     # walls opened either way


def test_inexact_input_is_refused():
    plan = _plan(P.poly([1, 0, 1]), P.poly([0, 1]))
    with pytest.raises((TypeError, AttributeError)):
        plan.arc([1.5], [0, 1], [("cross",)])
    with pytest.raises((TypeError, AttributeError)):
        _native.polynomial_sign_unit([0.5, 1])
    with pytest.raises(ValueError):
        plan.hermite(float("nan"), 0.0, 0.0, 1.0, 1.0, 1.0, 0.0, 1.0)
    with pytest.raises(ValueError):
        plan.arc([1], [0, 1], [("wedge",)])
    with pytest.raises(ValueError):
        _native.FencePlan([1, 0, 1], 0, [0, 1], 1)
    with pytest.raises(TypeError):
        _native.FencePlan([Fraction(1, 2)], 1, [0, 1], 1)


# ------------------------------------------------------------ launch blocks --- #

class _Iv:
    """A closed rational interval: the reference for the backend's arithmetic."""

    def __init__(self, lo, hi=None):
        self.lo = Fraction(lo)
        self.hi = self.lo if hi is None else Fraction(hi)

    def __add__(self, o):
        o = o if isinstance(o, _Iv) else _Iv(o)
        return _Iv(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o):
        o = o if isinstance(o, _Iv) else _Iv(o)
        return _Iv(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self):
        return _Iv(-self.hi, -self.lo)

    def __mul__(self, o):
        if not isinstance(o, _Iv):
            o = Fraction(o)
            return _Iv(self.lo*o, self.hi*o) if o >= 0 else _Iv(self.hi*o, self.lo*o)
        c = (self.lo*o.lo, self.lo*o.hi, self.hi*o.lo, self.hi*o.hi)
        return _Iv(min(c), max(c))

    def sq(self):
        lo, hi = self.lo*self.lo, self.hi*self.hi
        if self.lo <= 0 <= self.hi:
            return _Iv(0, max(lo, hi))
        return _Iv(min(lo, hi), max(lo, hi))


def _poly_range(poly, lo, hi):
    if not poly:
        return _Iv(0)
    if lo == hi:
        return _Iv(P.eval_at(poly, lo))
    b = _bernstein(list(_compose(poly, P.poly([lo, hi - lo]))))
    return _Iv(min(b), max(b))


def _python_launch(A, B, corners, s, kappa, c, b_lo, b_hi, max_pieces=6000):
    """The launch-block conditions in Fractions, in the backend's order.
    Returns the verdict and the exact bound of |F|^2 (None unless (C2) holds)."""
    X = [(Fraction(x), Fraction(y)) for x, y in corners]
    s0, s1 = Fraction(s[0]), Fraction(s[1])
    u0, u1 = -s1, s0
    k2, c = Fraction(kappa)**2, Fraction(c)
    out = dict(orientation=0, saddle_inside=False, side=(False, False),
               exit=(False, False), cone=False, pieces=0)

    def side_of(j, z):
        p, q = X[j], X[(j + 1) % 4]
        return (q[0] - p[0])*(z[1] - p[1]) - (q[1] - p[1])*(z[0] - p[0])

    turns = [side_of(j, X[(j + 2) % 4]) for j in range(4)]
    if all(v > 0 for v in turns):
        orient = 1
    elif all(v < 0 for v in turns):
        orient = -1
    else:
        return out, None
    out["orientation"] = orient
    rA, rB = _poly_range(A, b_lo, b_hi), _poly_range(B, b_lo, b_hi)
    if not rA.lo > 0:
        return out, None
    quotients = [rB.lo/rA.lo, rB.lo/rA.hi, rB.hi/rA.lo, rB.hi/rA.hi]
    box = [(a, b) for a in (min(quotients), max(quotients)) for b in (b_lo, b_hi)]
    if not all(side_of(j, z)*orient > 0 for z in box for j in range(4)):
        return out, None
    out["saddle_inside"] = True
    flags = []
    for j in range(4):
        p, q = X[j], X[(j + 1) % 4]
        pa, pb = [p[0], q[0] - p[0]], [p[1], q[1] - p[1]]
        sQ, sU, sC = (_python_sign_on_unit(_python_form(A, B, pa, pb, f))
                      for f in (("cone", s0, s1, k2), ("linear", u0, u1), ("cross",)))
        flags.append(sQ == 1 if j in (1, 3)
                     else (sU == (1 if j == 0 else -1) and sC == -orient))
    out["exit"], out["side"] = (flags[0], flags[2]), (flags[1], flags[3])
    if not all(flags):
        return out, None
    Ap, Bp = P.deriv(A), P.deriv(B)
    App, Bpp = P.deriv(Ap), P.deriv(Bp)
    d_s = (X[0][0] - X[3][0], X[0][1] - X[3][1])
    d_t = (X[2][0] - X[3][0], X[2][1] - X[3][1])
    d_st = (X[1][0] - X[0][0] - X[2][0] + X[3][0], X[1][1] - X[0][1] - X[2][1] + X[3][1])

    def image(u, v):
        return (X[3][0] + u*d_s[0] + v*d_t[0] + u*v*d_st[0],
                X[3][1] + u*d_s[1] + v*d_t[1] + u*v*d_st[1])

    todo = [(Fraction(0), Fraction(1), Fraction(0), Fraction(1))]
    used, phi = 0, Fraction(0)
    while todo:
        ua, ub, va, vb = todo.pop()
        used += 1
        if used > max_pieces:
            out["pieces"] = used
            return out, None
        z = [image(u, v) for u in (ua, ub) for v in (va, vb)]
        a = _Iv(min(q[0] for q in z), max(q[0] for q in z))
        b = _Iv(min(q[1] for q in z), max(q[1] for q in z))
        rA, rAp, rApp = (_poly_range(q, b.lo, b.hi) for q in (A, Ap, App))
        rB, rBp, rBpp = (_poly_range(q, b.lo, b.hi) for q in (B, Bp, Bpp))
        h11, h12, h22 = rA*2, a*rAp*2 - rBp*2, a.sq()*rApp - a*rBpp*2
        gss = h11*(s0*s0) + h12*(2*s0*s1) + h22*(s1*s1)
        gsu = h11*(s0*u0) + h12*(s0*u1 + s1*u0) + h22*(s1*u1)
        guu = h11*(u0*u0) + h12*(2*u0*u1) + h22*(u1*u1)
        t11, t22, t12 = gss*2 - c, -(guu*(2*k2)) - c, gsu*(1 - k2)
        if t11.lo > 0 and t22.lo > 0 and (t11*t22 - t12.sq()).lo > 0:
            fa, fb = rB*2 - a*rA*2, a*rBp*2 - a.sq()*rAp
            phi = max(phi, (fa.sq() + fb.sq()).hi)
            continue
        if ub - ua < Fraction(1, 2**40) and vb - va < Fraction(1, 2**40):
            out["pieces"] = used
            return out, None
        lu = max(abs(z[2][0] - z[0][0]), abs(z[2][1] - z[0][1]))
        lv = max(abs(z[1][0] - z[0][0]), abs(z[1][1] - z[0][1]))
        if lu >= lv:
            um = (ua + ub)/2
            todo += [(ua, um, va, vb), (um, ub, va, vb)]
        else:
            vm = (va + vb)/2
            todo += [(ua, ub, va, vm), (ua, ub, vm, vb)]
    out["cone"], out["pieces"] = True, used
    return out, phi


def _native_launch(plan, corners, s, kappa, c, b_lo, b_hi, max_pieces=6000):
    v = plan.launch_block([x for q in corners for x in q], s[0], s[1], kappa, c,
                          b_lo, b_hi, max_pieces)
    bound = v.pop("speed2_bound")
    return v, bound


def _block(center, s, rho_u, rho_s):
    u = (-s[1], s[0])
    return [(center[0] + i*rho_u*u[0] + j*rho_s*s[0], center[1] + i*rho_u*u[1] + j*rho_s*s[1])
            for i, j in ((1, -1), (1, 1), (-1, 1), (-1, -1))]


def test_launch_block_known_case():
    # A = 1 + b^2, B = b: a saddle at the origin, Hessian [[2, -2], [-2, 0]]
    A, B = P.poly([1, 0, 1]), P.poly([0, 1])
    plan = _plan(A, B)
    s, kappa = (-0.85, 0.53), 0.5
    corners = _block((0.0, 0.0), s, 0.25, 0.25*kappa*(5**0.5 - 1)/(5**0.5 + 1)*2)
    zero = Fraction(0)
    v, bound = _native_launch(plan, corners, s, kappa, 0.25, zero, zero)
    assert v == dict(orientation=-1, saddle_inside=True, side=(True, True),
                     exit=(True, True), cone=True, pieces=1)
    assert 0.5 < bound < 2.0
    # the same block away from the saddle: nothing after (C1) is evaluated
    away = [(a + 0.5, b) for a, b in corners]
    v, _ = _native_launch(plan, away, s, kappa, 0.25, zero, zero)
    assert v == dict(orientation=-1, saddle_inside=False, side=(False, False),
                     exit=(False, False), cone=False, pieces=0)
    # corners out of order: not convex
    v, _ = _native_launch(plan, [corners[0], corners[2], corners[1], corners[3]],
                          s, kappa, 0.25, zero, zero)
    assert v["orientation"] == 0 and not v["saddle_inside"]
    # a margin the Hessian cannot give: (C2) is not shown, and says so
    v, bound = _native_launch(plan, corners, s, kappa, 5.0, zero, zero, 200)
    assert v["exit"] == (True, True) and not v["cone"] and bound == 0.0
    # a wide interval for the saddle's b no longer fits in the block
    v, _ = _native_launch(plan, corners, s, kappa, 0.25, Fraction(-1, 2), Fraction(1, 2))
    assert not v["saddle_inside"]
    with pytest.raises(ValueError):
        _native_launch(plan, corners, s, 0.0, 0.25, zero, zero)
    with pytest.raises(ValueError):
        _native_launch(plan, corners, (0.0, 0.0), kappa, 0.25, zero, zero)
    with pytest.raises((TypeError, AttributeError)):
        _native_launch(plan, corners, s, kappa, 0.25, 0.0, 0.0)


def test_launch_block_matches_reference(d2):
    """Candidate blocks at the saddles of a model, largest to very small:
    every entry of the verdict, the piece count and the bound of |F|^2."""
    from spong import sturm
    m, e = d2
    A, B = P.poly(m.alpha), P.poly(m.beta)
    plan = _plan(A, B)
    kernel = m._native_kernel
    kinds = set()
    for q in e.points:
        if q.kind != "saddle":
            continue
        center = (0.0 if q.source == "B" else float(q.a), float(q.b))
        h11, h12, h22 = (float(x) for x in kernel.hessian(*center))
        rad = ((0.5*(h11 - h22))**2 + h12*h12)**0.5
        lam_s, lam_u = 0.5*(h11 + h22) + rad, 0.5*(h11 + h22) - rad
        v = (h12, lam_s - h11) if abs(lam_s - h11) > abs(lam_s - h22) else (lam_s - h22, h12)
        n = (v[0]*v[0] + v[1]*v[1])**0.5
        s = (v[0]/n, v[1]/n)
        poly = {"B": m.beta, "N": m.N, "H": m.critical_reduced}[q.source]
        iv = sturm.refine(poly, q.interval, Fraction(1, 2**90))
        b_lo, b_hi = Fraction(iv.lo), Fraction(iv.hi)
        kappa = 0.5
        theta = kappa*abs(lam_u)/lam_s
        for c in (min(lam_s, kappa*kappa*abs(lam_u)), 4.0*lam_s):
            rho = 1.0
            for _ in range(10):
                corners = _block(center, s, rho, 2.0*theta*rho)
                rho *= 0.4
                got, bound = _native_launch(plan, corners, s, kappa, c, b_lo, b_hi, 300)
                want, phi = _python_launch(A, B, corners, s, kappa, c, b_lo, b_hi, 300)
                assert got == want, (corners, s, c)
                if want["cone"]:
                    assert Fraction(bound) >= phi
                    assert Fraction(bound) <= phi*(1 + Fraction(1, 2**50))
                kinds.add((want["saddle_inside"], all(want["side"]) and all(want["exit"]), want["cone"]))
    assert (True, True, True) in kinds and (True, True, False) in kinds, kinds
    assert (True, False, False) in kinds, kinds

