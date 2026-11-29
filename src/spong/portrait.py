"""Assembly: enumeration → branches → skeleton, plus the certificate ledger.

SPONG_FOUNDING Part II, section 11.  A Portrait is a measurement: every
drawn object carries residuals a skeptic can recompute without trusting
the code that produced it.

Unstable connections are discovered by continuation against every minimum;
backbone order does not determine their destinations because a stable
separatrix may cross the backbone away from a critical point.  Stable branches
(separatrices) run to compute-box exit and carry the √d_eff certificate.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import os
import time

import numpy as np

from . import (atlas, charts, complex_structure, engine, hyperelliptic,
               sturm, topology)
from .model import Model


@dataclass
class Portrait:
    model: Model
    enumeration: sturm.Enumeration
    branches: list
    box: tuple                    # compute box (a_lo, a_hi, b_lo, b_hi)
    view: tuple | None
    ledger: dict = field(default_factory=dict)


def _trace_box(m: Model, display_box, scale: float = 1.35):
    """Larger integration box around the display view.

    The default view keeps the critical skeleton readable, but separatrices
    may leave that view and later pass through it again.  Trace against a
    larger box so rendering has those visible re-entry chords.
    """
    a0, a1, b0, b1 = display_box
    ac, bc = 0.5 * (a0 + a1), 0.5 * (b0 + b1)
    ah = 0.5 * scale * max(a1 - a0, 1.0)
    bh = 0.5 * scale * max(b1 - b0, 1.0)
    bmax = atlas.legal_max_b(m)
    return (ac - ah, ac + ah, max(bc - bh, -bmax), min(bc + bh, bmax))


def _stable_trace_box(m: Model, display_box, stop_loss):
    """The box for STABLE branches: the bar's own sublevel set, exactly.

    A stable branch ascends, and the level bar stops it the moment L exceeds
    U*.  So the only region it can occupy is {L <= c} for a rational c >= U*,
    and the widest that region gets in a IS the box -- outside it the bar has
    necessarily fired already, so box_exit becomes impossible in a and can
    only mean the b limit, which is the genuine arithmetic edge.  Contrast
    _trace_box, which is derived from the DISPLAY view: a viewport has no
    business deciding when certification stops, and measured on 47 untargeted
    ensemble cases it stopped stable branches before the bar could fire,
    losing the certificate (fp64_unresolved, stable_escape_unresolved) on
    every one.  It also cost work rather than saving it -- a branch that
    leaves the display box gets no bar, so the machinery keeps grinding:
    3738 -> 2107, 5351 -> 4188, 5581 -> 3212 stable vertices on three of
    those cases, longest branch 1527 -> 541.

    EXACT, not sampled.  With w = a - a*, L = u + Aw^2, so on L = c
    (aA - B)^2 = -P where P = (C-c)A - B^2 is the level polynomial.  The
    extreme |a| on that set has dL/db = 0, and dL/db = a(aA' - 2B'), so it
    lies either on a = 0 (which contributes nothing to a maximum) or on the
    b-nullcline a = 2B'/A' -- the same curve the pinned stable tails ride.
    Substituting and clearing denominators,

        Q(b) = (2AB' - A'B)^2 + P A'^2 = 0,

    whose real roots Sturm isolates exactly; the extreme a values are the
    SIGNED 2B'/A' over those roots, together with the two b endpoints.  The
    far tail cannot win: A ~ b^(2d) drives the width to zero as |b| grows.

    The extremes are taken separately in each direction, NOT as a symmetric
    half-width: the sublevel set is centred on the backbone, and a* wanders,
    so sup|a| applied symmetrically is not a bound on the set.  Collapsing
    the two with abs() cut four ensemble cases that had certified before,
    each on the side where a* is displaced (seed 1647346713: the set reaches
    a = +1.108 while sup|a| gave 0.736).  The result is unioned with the
    display box as well, so this can only ever enlarge what the tracer had.

    c must be RATIONAL for any of this to be exact, and U* is algebraic (the
    saddle b is a root of B*N).  The float bar is already inflated upward for
    exactly this reason, so any rational c >= U* serves and a larger c only
    enlarges the box -- conservative in the safe direction.  c is rounded UP
    to four significant digits, which keeps its denominator small; that turns
    out not to matter for cost (the level polynomial's coefficients are
    275 bits either way, inherited from the moments) but it costs nothing and
    keeps the object readable.

    ON DEMAND, because it is not cheap.  isolate_roots on Q costs about 7 s
    at degree 64 (tricky-d11) and 48 s at degree 100 (thrash) -- intrinsic to
    the degree, not to coefficient size: the integer-primitive form measures
    the same, and an earlier reading that it was free was a Sturm-cache hit
    from a previous call on the same polynomial.  So the caller traces with
    the display box first and only pays this when a stable branch actually
    comes back box_exit, which is the only case where the display box has
    truncated anything.  Zero cost on a portrait that already certifies.
    """
    from fractions import Fraction
    from . import merge_tree
    from . import _poly as P

    a0, a1, b0, b1 = display_box
    bmax = atlas.legal_max_b(m)
    old = _trace_box(m, display_box)
    if stop_loss is None or not np.isfinite(stop_loss):
        return (old[0], old[1], -bmax, bmax)
    # A small-denominator rational strictly above the bar (see the docstring):
    # ceil to 4 significant digits, which is exact in Fraction and keeps the
    # Sturm chain's coefficients small.
    s = float(stop_loss)
    if s == 0.0:
        c = Fraction(1, 2**20)
    else:
        exp = int(np.floor(np.log10(abs(s)))) - 3
        q = Fraction(10) ** exp
        c = Fraction(int(np.ceil(s / float(q))) + 1) * q
    if c < Fraction(s):                      # never below the bar
        c = Fraction(s)
    Pc = merge_tree.level_polynomial(m, c)
    Ap = P.deriv(m.alpha)
    Bp = P.deriv(m.beta)
    # (2AB' - A'B)^2 + P A'^2
    lhs = P.sub(P.scale(P.mul(m.alpha, Bp), Fraction(2)), P.mul(Ap, m.beta))
    Q = P.add(P.mul(lhs, lhs), P.mul(Pc, P.mul(Ap, Ap)))
    cand = [old[0], old[1]]
    try:
        for iv in sturm.isolate_roots(Q):
            iv = sturm.refine(Q, iv, Fraction(1, 2**48))
            b = float(iv.mid)
            apv = float(np.polyval(np.asarray(Ap, dtype=float)[::-1], b))
            bpv = float(np.polyval(np.asarray(Bp, dtype=float)[::-1], b))
            if apv != 0.0:
                cand.append(2.0 * bpv / apv)          # SIGNED
    except Exception:
        # No exact answer available: keep what the tracer had rather than
        # substituting a sampled maximum.
        return (old[0], old[1], -bmax, bmax)
    for b in (-bmax, bmax):
        A = float(m.A(b))
        if A > 0.0:
            u = float(m.L(float(m.a_star(b)), b))
            half = np.sqrt(max(float(c) - u, 0.0) / A)
            astar = float(m.a_star(b))
            cand.extend((astar - half, astar + half))
    cand = [x for x in cand if np.isfinite(x)]
    lo, hi = min(cand), max(cand)
    # Outward slack: the box must CONTAIN the sublevel set, and the
    # candidates are evaluated in floating point.
    pad = 1e-12 * max(abs(lo), abs(hi), 1.0)
    return (lo - pad, hi + pad, -bmax, bmax)


def _unstable_trace_box(m: Model, box):
    """The box for UNSTABLE branches in a: the roof's own sublevel set.

    A descending branch from a saddle s stays in {L < u(s)}, and u <= C.
    With L = u + A(a - a*)^2 and C - u = B^2/A,

        L <= C   <=>   (a - a*)^2 <= (B/A)^2 = a*^2,

    so {L <= C} is exactly the region between the line a = 0 and the curve
    a = 2a*(b).  Every unstable branch therefore has a between
    min(0, 2 inf a*) and max(0, 2 sup a*), whatever its saddle and whatever
    the view.  a* = B/A tends to zero at both ends (deg A > deg B), so its
    extremes are attained at real roots of A B' - A' B.

    Against this a-extent an unstable branch cannot leave through an a
    side.  In b there is no such confinement -- a launch component can be
    unbounded and still hold a minimum -- so the b limits are opened to
    atlas.legal_max_b, the arithmetic's own edge, and box_exit can then
    only mean that edge.  Contrast _trace_box, whose extents come from the
    DISPLAY view in both directions.  Measured on the deg g = 1 family
    (ordinary linear regression: one roof saddle, one minimum), the branch
    to the minimum swings out to a ~ 2a* across the flat strip, left the
    display box there or overshot the minimum in b past the view's edge,
    and was handed to the escape certificate as an exit -- 21 of 88 such
    cases lost their certificate that way (unstable_endpoint_unresolved).

    The candidates are evaluated in floating point and padded outward;
    nothing is certified by this box, so an a-extent that came out too
    small could only reproduce the refusal.
    """
    from fractions import Fraction
    from . import _poly as P

    A, B = m.alpha, m.beta
    numerator = P.sub(P.mul(A, P.deriv(B)), P.mul(P.deriv(A), B))
    cand = [box[0], box[1], 0.0]
    try:
        for iv in sturm.isolate_roots(numerator):
            iv = sturm.refine(numerator, iv, Fraction(1, 2**48))
            b = Fraction(iv.mid)
            cand.append(2.0 * float(P.eval_at(B, b) / P.eval_at(A, b)))
    except Exception:
        # No exact answer available: keep what the tracer had rather than
        # substituting a sampled maximum.
        return box
    cand = [x for x in cand if np.isfinite(x)]
    lo, hi = min(cand), max(cand)
    pad = 1e-9 * max(abs(lo), abs(hi), 1.0)
    bmax = atlas.legal_max_b(m)
    return (lo - pad, hi + pad, min(box[2], -bmax), max(box[3], bmax))


def _unstable_stub(s, direction):
    return next((stub for stub in s.stubs
                 if stub.manifold == "unstable"
                 and stub.b_direction == direction), None)


def _stable_stub(s, sign, m):
    candidates = [stub for stub in s.stubs if stub.manifold == "stable"]
    if not candidates:
        return None
    def w_departure(stub):
        curve = np.asarray(stub.curve)
        if len(curve) < 2:
            return 0.0
        a, b = curve[-1]
        return float(a - m.a_star(b))
    return next((stub for stub in candidates
                 if sign*w_departure(stub) > 0), None)


def _exits_left_open(m: Model, e, unstable, candidates):
    """Of the display-box exits, those the exact merge tree does not settle.

    A box_exit whose last traced point lies in a sublevel component with no
    critical point and exactly one open end is an escape whatever the box:
    the orbit through that point descends, cannot leave the component and
    has nowhere in it to converge (merge_tree.widest_escape_component, the
    audit's own primary route for an unstable escape).  Retracing it against
    the roof's sublevel set cannot end in a capture, which is the only
    outcome a retrace is adopted for.  It can only follow the branch out
    along the backbone, where the steps shrink with the field and the trace
    stops at binary64's horizon long before the legal b limit.  Measured on
    two-independent-connections at Lambda = 1.28, where the roof saddle's
    branch passes the outer saddle and escapes while its launch component
    still holds a minimum: 1.1e6 native steps from b = 3.2 to b = 4.96, a
    delegate, a whole-segment Python replay, abort_step_failure, minutes of
    work for a result that is thrown away.

    Having a minimum in the launch component does not make an exit a display
    exit; the component can be unbounded as well.  The tree is built only
    when there is a candidate, which is rare.  When it cannot be built, or
    cannot place a point, that candidate is retraced as before.
    """
    from . import merge_tree
    arithmetic = (ArithmeticError, OverflowError, ValueError, ZeroDivisionError)
    try:
        tree = merge_tree.build(m, e)
    except arithmetic:
        return list(candidates)
    still_open = []
    for i in candidates:
        br = unstable[i]
        try:
            settled = merge_tree.widest_escape_component(
                m, e, tree, float(br.Y[-1][0]), float(br.Y[-1][1]))
        except arithmetic:
            settled = None
        if settled is None:
            still_open.append(i)
        else:
            br.diag["unstable_box_retrace_skipped"] = "exact_merge_tree_escape"
    return still_open


def _capture_radius(e: sturm.Enumeration, ds: float) -> float:
    """An isolated endpoint neighbourhood, never merely four huge chords.

    The continuation engine historically used ``4*ds``.  On a connection
    thousands of units long that radius can contain a different critical
    point, so an all-minima discovery trace can be assigned to the wrong
    sink before it has entered any local sink neighbourhood.  Bound the
    radius by one eighth of the critical-point separation; the resulting
    balls are disjoint from one another and from every saddle.
    """
    points = e.points
    separation = min(
        (float(np.hypot(p.a-q.a, p.b-q.b))
         for i, p in enumerate(points) for q in points[i+1:]),
        default=np.inf)
    return float(min(4.0*ds, separation/8.0))


def _trace_branches(m: Model, e, box, display_view, geometry_level: int,
                    arrival_policy: str, _potential_clock=None,
                    _potential_n_levels=None, _on_capture=None) -> list:
    """Every separatrix of the portrait, stable then unstable."""
    branches = []
    # Stable separatrices are computed first for readability of this routine,
    # NOT because unstable branches consume them: the unstable loop below
    # reads only (m, e, box, display_view), and discovers destinations through
    # topology.sublevel_component_minima and capture against e.minima.  Every
    # branch here is independent of every other, which is what makes the two
    # loops parallelisable and the contact scan the only barrier.
    span_scale = max(display_view[3] - display_view[2],
                     display_view[1] - display_view[0])
    # Escalation must improve geometric resolution as well as enlarge the
    # trace box.  Merely extending the same sampled curves repeats identical
    # pre-terminal chord contacts at every level.  Halving the requested chord
    # scale lets dense collocation distinguish nearby invariant manifolds
    # before the exact terminal-product completion takes over.
    resolution_divisor = 2.0**geometry_level
    # Every tracer receives the exact critical skeleton: the potential-rate
    # phases bound their step by the distance to the nearest critical point
    # (charts.CRITICAL_STEP_FRACTION), which is what keeps a near-wall
    # branch from stepping through a saddle onto the wrong ray.
    critical_points = [(float(q.a), float(q.b)) for q in e.points]

    # THE LEVEL BAR.  A bounded ascent orbit converges to a critical point,
    # and every critical point has L = u(b*) <= U* (the highest saddle
    # loss; ascent cannot converge to a minimum).  So a stable branch that
    # has climbed past U* can never reach a critical point again: escape is
    # already certain, connections are already impossible (they live in
    # {L <= u(s')} <= U*), and the contact scan has nothing left to inspect
    # up there.  Stop tracing at the bar; the audit certifies the stop with
    # exact per-saddle comparisons, and rendering past it belongs to the
    # display extensions.  The float bar is inflated so a stop is only ever
    # LATE, never early -- the exact certificate does the deciding.
    _saddle_u = [float(m.L(float(m.a_star(q.b)), q.b)) for q in e.saddles]
    stop_loss = (max(_saddle_u)*(1.0 + 1e-9) + 1e-12) if _saddle_u else None

    def _stable_branch(task, trace_box=None):
        t0 = time.perf_counter()
        s, sign = task
        br = engine.trace_stable(
            m, s.b, sign, box=(box if trace_box is None else trace_box),
            ds=span_scale/(30000.0*resolution_divisor),
            critical_local=s.local,
            critical_stub=_stable_stub(s, sign, m),
            critical_points=critical_points,
            stop_loss=stop_loss)
        br.diag["saddle_b"] = s.b
        br.diag["stable_sign"] = sign
        if br.term == "box_exit" and len(br.Y) > 50:
            br.certs["asymptote"] = atlas.asymptote_certificate(m, br.Y)
        br.diag["branch_sec"] = time.perf_counter() - t0
        return br

    n_workers = engine.workers()
    stable_tasks = [(s, sign) for s in e.saddles for sign in (+1, -1)]
    stable = engine.map_ordered(_stable_branch, stable_tasks, workers=n_workers)
    # THE BOX IS NOT PART OF THE CERTIFICATE.  A stable branch that reaches
    # the level bar is certified without reference to any rectangle; one that
    # comes back box_exit has been truncated by the DISPLAY view, which has no
    # business deciding when certification stops -- measured on 47 untargeted
    # ensemble cases, every one lost its certificate that way
    # (stable_escape_unresolved), and retracing them against the bar's own
    # sublevel set both certified them AND cost fewer vertices, since a branch
    # denied its bar keeps being worked on.  Recomputing that box is expensive
    # at high degree, so it is paid only here, only when a box_exit says the
    # display view actually got in the way.
    if (os.environ.get("SPONG_STABLE_DISPLAY_BOX", "") in ("", "0")
            and any(br.term == "box_exit" for br in stable)):
        sb = _stable_trace_box(m, display_view, stop_loss)
        redo = [i for i, br in enumerate(stable) if br.term == "box_exit"]
        again = engine.map_ordered(
            lambda t: _stable_branch(t, trace_box=sb),
            [stable_tasks[i] for i in redo], workers=n_workers)
        for i, br in zip(redo, again):
            br.diag["stable_box_retrace"] = {
                "from_term": stable[i].term, "box_a": [sb[0], sb[1]],
                "box_b": [sb[2], sb[3]]}
            stable[i] = br
    branches.extend(stable)

    discovery_ds = max(display_view[3]-display_view[2],
                       display_view[1]-display_view[0]) / (
                           30000.0*resolution_divisor)
    def _unstable_branch(task, trace_box=None):
        # ---- unstable branches: discover capture, never prescribe it --- #
        t0 = time.perf_counter()
        s, direction = task
        tbox = box if trace_box is None else trace_box
        stub = _unstable_stub(s, direction)
        feasible = topology.sublevel_component_minima(
            m, e, stub.curve[-1]) if stub is not None else list(e.minima)
        same_side = [
            q for q in feasible if direction*(q.b-s.b) > 0.0]
        b_exit = tbox[3] if direction > 0 else tbox[2]
        a_exit = float(m.a_star(b_exit))
        direct = same_side[0] if len(same_side) == 1 else None
        nominal = ((direct.a, direct.b) if direct is not None
                   else (a_exit, b_exit))
        trace_ds = discovery_ds
        if direct is not None:
            db_direct = abs(direct.b-s.b)
            chord_direct = float(np.hypot(
                direct.a-s.a, direct.b-s.b))
            trace_ds = max(
                db_direct/(4000.0*resolution_divisor),
                chord_direct/(8000.0*resolution_divisor))
        br = engine.trace_unstable(
            m, s.b, nominal, box=tbox,
            ds=trace_ds,
            cap_r=_capture_radius(e, trace_ds),
            critical_local=s.local,
            critical_stub=stub,
            arrival_local=(direct.local if direct is not None else None),
            candidate_minima=same_side,
            candidate_enumeration=e,
            capture_targets=[(q.a, q.b) for q in same_side],
            critical_points=critical_points,
            potential_clock=_potential_clock,
            potential_n_levels=_potential_n_levels)
        br.diag["saddle_b"] = s.b
        br.diag["unstable_direction"] = direction
        br.diag["sublevel_candidate_b"] = [
            float(q.b) for q in same_side]
        br.diag["sublevel_unique"] = direct is not None
        if br.term == "capture":
            destination = min(
                e.minima,
                key=lambda q: (br.Y[-1, 0]-q.a)**2
                + (br.Y[-1, 1]-q.b)**2)
            # Discovery establishes topology; now retrace at a resolution
            # scaled to the observed finite connection.  This is a
            # numerical refinement, not a prior destination assumption.
            db = abs(destination.b-s.b)
            chord = float(np.hypot(destination.a-s.a, db))
            refine_ds = max(db/4000.0, chord/8000.0)
            refine_cap_r = _capture_radius(e, refine_ds)
            refined = engine.trace_unstable(
                m, s.b, (destination.a, destination.b), box=tbox,
                ds=refine_ds, cap_r=refine_cap_r,
                critical_local=s.local,
                critical_stub=_unstable_stub(s, direction),
                arrival_local=destination.local,
                # The coarse trace proposes a scale, not a topological
                # label.  Keep every minimum live during refinement:
                # otherwise a coarse separatrix crossing can nominate
                # the wrong basin and the refined integral curve reaches
                # its true minimum with capture artificially disabled.
                capture_targets=[(q.a, q.b) for q in e.minima],
                critical_points=critical_points,
                potential_clock=_potential_clock,
                potential_n_levels=_potential_n_levels)
            if refined.term == "capture":
                destination = min(
                    e.minima,
                    key=lambda q: (refined.Y[-1, 0]-q.a)**2
                    + (refined.Y[-1, 1]-q.b)**2)
                br = refined
                br.diag["connection_discovered"] = True
                br.diag["target"] = (destination.a, destination.b)
                br.certs["connection_ok"] = (
                    abs(br.Y[-1, 0]-destination.a) < 1e-9
                    and abs(br.Y[-1, 1]-destination.b) < 1e-9)
            else:
                # A coarse discovery capture is only a candidate label.
                # Never retain its long straight connector when the
                # target-specific retrace cannot reproduce the capture.
                br = refined
                br.diag["candidate_target"] = (
                    destination.a, destination.b)
                br.diag["target"] = None
                br.certs["connection_ok"] = False
        else:
            br.diag["target"] = None
            br.certs["connection_ok"] = br.term in ("box_exit", "level_bar")
        br.diag["saddle_b"] = s.b
        br.diag["unstable_direction"] = direction
        br.diag["branch_sec"] = time.perf_counter() - t0
        if _on_capture is not None and br.term == "capture" and br.certs["connection_ok"]:
            job = _on_capture(m, e, s, direction, destination)
            if job is not None:
                br.diag["residual_job"] = job
        return br

    unstable_tasks = [(s, direction)
                      for s in e.saddles for direction in (+1, -1)]
    unstable = engine.map_ordered(
        _unstable_branch, unstable_tasks, workers=n_workers)
    # THE BOX IS NOT PART OF THE CERTIFICATE, on this side either.  An
    # unstable branch whose launch component holds a minimum and which comes
    # back box_exit may only have left the DISPLAY view: swung wide in a
    # across the flat strip, or overshot the minimum in b.  Retrace those
    # against the roof's sublevel set and the legal b limit (see
    # _unstable_trace_box).  Paid only when it happens: the box needs one
    # root isolation at degree deg A + deg B - 1.
    def _display_exit(br):
        # No minimum in the launch component on this side means the branch
        # can only escape, and where it left the view does not matter.
        return (br.term == "box_exit"
                and bool(br.diag.get("sublevel_candidate_b")))

    if os.environ.get("SPONG_UNSTABLE_DISPLAY_BOX", "") in ("", "0"):
        redo = [i for i, br in enumerate(unstable) if _display_exit(br)]
        if redo:
            # The exact merge tree first: an exit it already settles as an
            # escape is not a display exit, and its retrace is discarded.
            redo = _exits_left_open(m, e, unstable, redo)
        if redo:
            ub = _unstable_trace_box(m, box)
            if ub != tuple(box):
                again = engine.map_ordered(
                    lambda t: _unstable_branch(t, trace_box=ub),
                    [unstable_tasks[i] for i in redo], workers=n_workers)
                for i, br in zip(redo, again):
                    # Adopt the retrace only when it found the minimum.  One
                    # that still leaves is a genuine exit at the legal b
                    # limit, and the first trace already records an exit in
                    # the box the audit is given.
                    if br.term != "capture":
                        continue
                    br.diag["unstable_box_retrace"] = {
                        "from_term": unstable[i].term,
                        "box_a": [ub[0], ub[1]], "box_b": [ub[2], ub[3]]}
                    unstable[i] = br
    branches.extend(unstable)

    if arrival_policy == 'checked_native':
        from .native_arrival import refine_branches
        branches = refine_branches(m, e, branches)
    return branches


def compute(m: Model, view=None, geometry_level: int = 0,
            _enumeration=None, _display_view=None,
            _genericity=None, _skip_audit: bool = False,
            pair_contact_policy: str = "order_sweep",
            _potential_clock=None,
            _potential_n_levels: int | None = None,
            arrival_policy: str = 'legacy', _branches=None,
            _on_capture=None) -> Portrait:
    """Compute the certified portrait inside the §8b box contract.

    _skip_audit returns the geometry with NO topology certificate.  It exists
    for viewers: drawing needs the curves, which the branch tracing already
    produced, while the audit is what costs -- 714s of an 808s level-0
    portrait on linear-target-d17-thrash.  The resulting ledger reports status
    ``not_audited`` and must never be presented as a verdict.

    ``pair_contact_policy`` selects the production loss-level order sweep,
    its chord-verdict shadow comparison, or the former chord audit; see
    :func:`spong.topology.audit`.

    ``arrival_policy='checked_native'`` replaces terminal capture connectors
    with independently checked native analytic arrivals. A refused proposal
    leaves an explicitly aborted prefix, never an accepted fallback chord.
    This local sampled check does not promote a portrait certificate.
    """
    if arrival_policy not in ('legacy', 'checked_native'):
        raise ValueError('arrival_policy')
    e = (_enumeration if _enumeration is not None else
         sturm.materialize_stubs(m, sturm.enumerate_critical_points(m)))
    display_view = (_display_view if _display_view is not None else
                    atlas.compute_box(m, e, view=view))
    box = _trace_box(m, display_view, scale=1.35*(2.0**geometry_level))
    gen = _genericity if _genericity is not None else atlas.genericity(m)

    # _branches: separatrices already traced for this same model, enumeration,
    # box and geometry level.  Tracing is deterministic, so a caller holding
    # them (the inspector, between its two stages) need not trace again.
    branches = (list(_branches) if _branches is not None else
                _trace_branches(m, e, box, display_view, geometry_level,
                                arrival_policy, _potential_clock,
                                _potential_n_levels, _on_capture))

    p = Portrait(m, e, branches, box,
                 view if view is not None else display_view)
    _t_ledger = time.perf_counter()
    p.ledger = build_ledger(p, gen)
    p.ledger['arrival_policy'] = arrival_policy
    from .trajectory_check import inspect_trajectory
    p.ledger["trajectory_evidence"] = [
        inspect_trajectory(m, br) for br in branches]
    _t_audit = time.perf_counter()
    if _skip_audit:
        p.ledger["topology"] = {
            "status": "not_audited",
            "resolution_reason": "audit_skipped",
            "forbidden_count": 0, "ambiguous_count": 0,
            "branch_inventory": {}, "attempts": [],
        }
    else:
        p.ledger["topology"] = topology.audit(
            m, e, branches, box,
            pair_contact_policy=pair_contact_policy)
    # NON-MORSE IS NOT CERTIFIABLE HERE.  The audit's "certified" is a
    # statement about the branch inventory and the contact scan, and its
    # inventory counts two stubs per SADDLE: a degenerate critical point
    # contributes no stubs, no branches and no expectation, so the books
    # balance while a critical point of the loss is missing from them
    # entirely.  Measured 2026-09-19 on deg f = 1, deg g = 13 with exact
    # small-integer coefficients (f = (0,-1)): a degenerate point at b = 0
    # with u = 1/12, sitting between two minima in the merge tree, and the
    # audit returned "certified" with 8 expected against 8 observed on each
    # side.
    #
    # resolution.resolve() has always refused these upstream -- its terminal
    # is CERTIFIED_NON_MORSE and it never calls this function -- but callers
    # that use certified_compute directly (qualify_parallel among them) read
    # this key, and would score the model as certified.  The word is scoped
    # here so it cannot be read as a global verdict by whoever asks.
    #
    # DEPICTION IS DEFERRED, not merely unimplemented: there is no settled
    # way to draw even the non-Morse cases we understand (f = g = x^m has
    # continuous CURVES of critical points), and for floating-point f, g or
    # inexact moments a backward-stable depiction of a non-Morse portrait is
    # probably meaningless -- the neighbouring representable models are
    # Morse, so the picture would be of nothing nearby.
    if not e.morse:
        p.ledger["topology"]["status"] = "non_morse"
        p.ledger["topology"]["resolution_reason"] = "exact_non_morse"
    _t_done = time.perf_counter()
    # Branch tracing is a small minority of a portrait: measured on
    # tricky-d11, 8.2s of branches against 143s of wall.  The certificate
    # pass and the contact scan both walk every vertex of every branch --
    # about 1.9M of them -- and the scan is pairwise.  Record the split so
    # the next optimisation is aimed rather than guessed.
    #
    # Under its own key: certified_compute rebuilds ledger["timing"] after
    # this returns, so anything written there is lost.
    p.ledger["phase_timing"] = {
        "branch_sec": sum(float(br.diag.get("branch_sec", 0.0))
                          for br in branches),
        "ledger_sec": _t_audit - _t_ledger,
        "audit_sec": _t_done - _t_audit,
        "branch_vertices": sum(len(br.Y) for br in branches),
        "n_branches": len(branches),
    }
    p.ledger["topology"]["geometry_level"] = geometry_level
    p.ledger["summary"]["topology_status"] = p.ledger["topology"]["status"]
    p.ledger["summary"]["representation_attested"] = (
        p.ledger["topology"].get("unattested_turn_count", 0) == 0)
    return p


def certified_compute(m: Model, view=None, max_geometry_level: int = 2,
                      _enumeration=None,
                      pair_contact_policy: str = "order_sweep",
                      arrival_policy: str = 'legacy',
                      _branches=None, _on_capture=None) -> Portrait:
    """Step up the portraitist until topology certifies or explicitly refuse.

    _branches, when given, are the separatrices at geometry level 0.
    """
    # Geometry escalation must not redo the exact zero-dimensional Morse
    # skeleton, its conditioned critical jets, or its materialized stubs.
    # Those are properties of the model and are deliberately upstream of the
    # interactive geometry machine.
    started = time.perf_counter()
    enumeration = (_enumeration if _enumeration is not None else
                   sturm.enumerate_critical_points(m))
    enumerated = time.perf_counter()
    if not all(q.stubs for q in enumeration.saddles):
        enumeration = sturm.materialize_stubs(m, enumeration)
    stubbed = time.perf_counter()
    display_view = atlas.compute_box(m, enumeration, view=view)
    genericity = atlas.genericity(m)
    attempts = []
    result = None
    for level in range(max_geometry_level+1):
        geometry_started = time.perf_counter()
        result = compute(
            m, view=view, geometry_level=level, _enumeration=enumeration,
            _display_view=display_view, _genericity=genericity,
            pair_contact_policy=pair_contact_policy, arrival_policy=arrival_policy,
            _branches=(_branches if level == 0 else None), _on_capture=_on_capture)
        top = result.ledger["topology"]
        attempts.append({
            "geometry_level": level, "status": top["status"],
            "reason": top["resolution_reason"],
            "forbidden": top["forbidden_count"],
            "ambiguous": top["ambiguous_count"],
            "uncertified_ends": sum(
                not x["certified"] for x in top["unstable_ends"]),
            "uncertified_tails": sum(
                not x["certified"] for x in top["stable_tails"]),
            "elapsed_sec": time.perf_counter()-geometry_started,
        })
        # Escalate ONLY for a resolution-sensitive refusal.  Finer chords
        # can genuinely repair `topology_contact`: an attested crossing
        # means these polylines are not faithful representatives of the
        # flow, which is a sampling failure and exactly what resolution
        # addresses.  Nothing else here is resolution-limited, so retrying
        # spends two more traces to reach the same verdict.
        #
        # `branch_abort` and `branch_inventory_incomplete` were already
        # excluded -- a partial manifold is not repaired by resolution.
        # The exact endpoint certificates (`unstable_endpoint_unresolved`,
        # `stable_escape_unresolved`) decide on the EXACT loss at the
        # traced terminal sample, and refining the chord does not move
        # where a trace captures or leaves the box.  And escalating a
        # budget refusal actively HURTS: level 2 carries about four times
        # the vertices, and it is the vertex count that breaches
        # `certification_segment_budget` and `certification_event_budget`
        # in the first place, so the retry is guaranteed to fail worse.
        if (top["status"] == "certified"
                or top["resolution_reason"] != "topology_contact"):
            break
    result.ledger["topology"]["attempts"] = attempts
    result.ledger["timing"] = {
        "enumeration_sec": enumerated-started,
        "stub_materialization_sec": stubbed-enumerated,
        "geometry_sec": sum(x["elapsed_sec"] for x in attempts),
        "total_sec": time.perf_counter()-started,
    }
    return result


def _max_turn_deg(Y: np.ndarray) -> float:
    if len(Y) < 3:
        return 0.0
    d = np.diff(Y, axis=0)
    seg = np.hypot(d[:, 0], d[:, 1])
    ok = (seg[:-1] > 1e-13) & (seg[1:] > 1e-13)
    if not ok.any():
        return 0.0
    dot = d[:-1, 0] * d[1:, 0] + d[:-1, 1] * d[1:, 1]
    ct = dot[ok] / (seg[:-1][ok] * seg[1:][ok])
    return float(np.degrees(np.arccos(np.clip(ct, -1.0, 1.0)).max()))


def build_ledger(p: Portrait, gen: dict, *,
                 certify_complex: bool | None = None) -> dict:
    """The certificate ledger (SPONG_FOUNDING §11), machine-checkable.

    ``certify_complex`` runs :func:`complex_structure.certify_backbone`,
    the exact Lehmer-Schur/Rouche divisor of the reduced backbone.  Measured
    cold by ``scripts/complex_backbone_probe.py``: 5.2 s on tricky-d11 and
    35.6 s on linear-target-d17-thrash, on the default ledger path of every
    portrait.  It is therefore opt-in, exactly like
    :func:`sturm.materialize_validated_launches`; ``None`` reads the
    ``SPONG_COMPLEX_LEDGER`` environment variable.
    """
    if certify_complex is None:
        certify_complex = os.environ.get(
            "SPONG_COMPLEX_LEDGER", "") not in ("", "0")
    e = p.enumeration
    balance = atlas.index_balance(p.model, e)
    complex_backbone = (complex_structure.certify_backbone(p.model)
                        if certify_complex else None)
    launch_objects = [
        stub.validated_launch for point in e.saddles for stub in point.stubs
        if stub.validated_launch is not None]
    launch_count = len(launch_objects)
    validated_launch_count = sum(
        bool(getattr(launch, "validated", False)) for launch in launch_objects)
    expected_launch_count = 4*len(e.saddles)
    portrait_launches_validated = (
        expected_launch_count > 0
        and launch_count == expected_launch_count
        and validated_launch_count == expected_launch_count)
    led = {
        "enumeration": {
            "n_critical": len(e.points),
            "n_min": len(e.minima),
            "n_saddle": len(e.saddles),
            "psi_positive[EXACT]": e.psi_positive,
            "morse[EXACT]": e.morse,
            "u2_alternation[EXACT]": e.alternates,
        },
        "genericity[EXACT]": gen,
        "index_balance[EXACT]": balance,
        "complex_backbone": (
            complex_backbone.as_dict() if complex_backbone is not None else {
                "status": "not_computed",
                "scope": ("opt-in: pass certify_complex=True or set "
                          "SPONG_COMPLEX_LEDGER=1; see "
                          "scripts/complex_backbone_probe.py for cost"),
            }),
        "hyperelliptic_pencil": {
            "generic_genus[EXACT]": hyperelliptic.generic_genus(p.model),
            "family": "y^2 = B^2 + (ell-C)A",
            "smale_object": (
                "same-fibre crossing disjointness of validated launch + "
                "trapping-tube holonomy; the one-sheet Abel gap is b-order, "
                "positive-genus unwrapped period transport pending"),
            "status": ("portrait local launches validated; "
                       "holonomy engine available"
                       if portrait_launches_validated else
                       "certificate engine present; portrait launch pending"),
            # Engine capabilities are static facts about the code, not
            # certificates about this portrait.  Only the materialized
            # flag below carries a per-portrait epistemic tag.
            "engine_capabilities[STATIC]": {
                "complete_fibre_divisors": True,
                "branch_point_regular_lifted_flow": True,
                "rational_flow_tubes": True,
                "same_sheet_b_order_gap": True,
                "genus_zero_residue_log_reduction": True,
                "genus_zero_definite_integral": True,
                "positive_genus_unwrapped_period_transport": False,
                "interval_local_launch_certifier": True,
            },
            "portrait_local_launches_materialized[VALIDATED]": (
                portrait_launches_validated),
            "local_launch_count": launch_count,
            "validated_local_launch_count": validated_launch_count,
            "expected_local_launch_count": expected_launch_count,
            "scope": ("the exact-rational local invariant-cone graph "
                      "certifier and its tube handoff are implemented; the "
                      "Python oracle remains opt-in until the GMP C kernel "
                      "makes launch materialization suitable for the default "
                      "portrait timing path"),
        },
        "local_launches": [],
        "branches": [],
    }
    for point in e.saddles:
        local = point.local
        eigenvalues = local.spectral.eigenvalues if local is not None else None
        ratio = (eigenvalues[1]/eigenvalues[0]
                 if eigenvalues is not None and eigenvalues[0] != 0 else None)
        backbone_clearance = (
            complex_backbone.pole_clearance(point.interval)
            if complex_backbone is not None else None)
        valley_clearance = (
            complex_backbone.valley_clearance(point.interval)
            if complex_backbone is not None else None)
        entry = {
            "b": float(point.b),
            "poincare_transverse_departure_ratio[HIGH_PRECISION]": ratio,
            "backbone_pole_clearance_lower[VALIDATED]": (
                float(backbone_clearance)
                if backbone_clearance is not None else None),
            "backbone_pole_clearance_lower_exact": (
                (backbone_clearance.numerator, backbone_clearance.denominator)
                if backbone_clearance is not None else None),
            "valley_chart_pole_clearance_lower[VALIDATED]": (
                float(valley_clearance)
                if valley_clearance is not None else None),
            "valley_chart_pole_clearance_lower_exact": (
                (valley_clearance.numerator, valley_clearance.denominator)
                if valley_clearance is not None else None),
            "scope": ("neither pole clearance is a Frobenius convergence "
                      "radius; any graph_launch entries below are independent "
                      "exact-rational invariant-cone certificates"),
        }
        launches = [stub.validated_launch.as_dict() for stub in point.stubs
                    if stub.validated_launch is not None]
        if launches:
            entry["graph_launches"] = launches
        led["local_launches"].append(entry)
    for br in p.branches:
        entry = {
            "kind": br.kind,
            "saddle_b": br.diag.get("saddle_b"),
            "term": br.term,
            "n_points": int(len(br.Y)),
            "angle_energy[RESIDUAL]": br.certs.get("angle_energy"),
            "angle_resolved": br.certs.get("angle_resolved"),
            "angle_unresolved": br.certs.get("angle_unresolved"),
            "backbone_residual[RESIDUAL]": br.certs.get("backbone_residual"),
            "max_turn_deg[RESIDUAL]": _max_turn_deg(br.Y),
        }
        if "seam_residual" in br.certs:
            entry["seam_residual[RESIDUAL]"] = br.certs["seam_residual"]
        if "connection_ok" in br.certs:
            entry["connection[RESIDUAL]"] = br.certs["connection_ok"]
        if "asymptote" in br.certs:
            entry["asymptote_residual[RESIDUAL]"] = \
                br.certs["asymptote"]["residual"]
        led["branches"].append(entry)

    led["summary"] = {
        "all_branches_clean": all(
            b["term"] in ("capture", "box_exit", "level_bar")
            for b in led["branches"]),
        "worst_angle_energy": max(
            (b["angle_energy[RESIDUAL]"] or 0.0) for b in led["branches"])
        if led["branches"] else 0.0,
        "worst_max_turn_deg": max(
            b["max_turn_deg[RESIDUAL]"] for b in led["branches"])
        if led["branches"] else 0.0,
        "balanced": balance["balanced"],
    }
    return led
