"""Tight fence proposals and whole-rung subdivision for a close saddle pass."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import partial
from math import isfinite, ulp
from time import perf_counter

from . import launch, mixed_trace as mixed, oblique, residual_trace
from .trace_fence import (
    Chart, Fence, GEOMETRIC_TOLERANCE as _GEOMETRIC_TOLERANCE, axis_charts,
    axis_entrance, axis_step_floor, controls, initial_axis_step, midpoint,
    project_rung, propose_fence, rung_deviation, snap, width_squared,
)

_STEP = Q(1, 128)
_TURN_STEP = Q(1, 8192)
_PARTITION_DEPTH = 4
_SAMPLES = (0., .25, .5, .75, 1.)
_ENTRANCE_REFUSAL_PROPOSALS = 6
_ENTRANCE_CLOSE_CAP = 2637
_ENTRANCE_UNSPLIT_LIMIT = 1024
_CLOSE_CAP = 3500
_LATE_OBLIQUE_LIMIT = 128
_LATE_AXIS_LIMIT = 2304
_SUBSEGMENT_LIMIT = 256


class _WorkLimitReached(RuntimeError):
    pass


class _PhaseBudget(mixed._Budget):
    def __init__(self, *, late, deadline=None):
        self.late = late
        self.total_limit = _CLOSE_CAP if late else _ENTRANCE_CLOSE_CAP
        super().__init__(2., self.total_limit, deadline=deadline)
        if late:
            self._start_phase("narrow oblique entrance", _LATE_OBLIQUE_LIMIT)
        else:
            self._start_phase("unsplit rung", _ENTRANCE_UNSPLIT_LIMIT)

    def _start_phase(self, phase, allowance):
        self.phase = phase
        self.limit = min(self.total_limit, self.proposals + allowance)
        self.boxes_remaining = allowance

    def start_whole_axis(self):
        if self.late:
            self.check_proposal_limit()
            self._start_phase("narrow whole-axis", _LATE_AXIS_LIMIT)

    def start_subsegment(self):
        phase = "narrow subsegment" if self.late else "subsegment"
        self._start_phase(phase, _SUBSEGMENT_LIMIT)

    def check_proposal_limit(self):
        if self.proposals >= self.limit and self.limit < self.total_limit:
            raise _WorkLimitReached(f"{self.phase} proposal cap")

    def check_box(self, positive_box, *bounds):
        if self.boxes_remaining == 0:
            raise _WorkLimitReached(f"{self.phase} oblique box cap")
        self.boxes_remaining -= 1
        return positive_box(*bounds)


@dataclass(frozen=True)
class Tail:
    fences: tuple[Fence, ...]
    level: Q


@dataclass(frozen=True)
class PartitionedConnection(mixed.Connection):
    """One checked prefix, followed by a continuation for each subsegment."""

    tails: tuple[Tail, ...]
    split_depth: int


@dataclass(frozen=True)
class Fallback:
    reason: str
    launch: launch.CheckedLaunch
    primary_proposals: int
    primary_fences: int


@dataclass(frozen=True)
class TraceResult:
    connection: mixed.Connection
    fallback: Fallback | None = None


def capture_at_launch(model, enumeration, witness, destination, *, tree=None):
    """Check whether the entire launch rung already lies in the capture component."""
    fate = mixed._Checks(model, enumeration, tree=tree).capture(witness.rung)
    if fate is None or enumeration.points[fate[1]] is not destination:
        return None
    return TraceResult(mixed.Connection(witness, (), *fate, 0))


def trace_residual_first(model, enumeration, saddle, direction, original_rung, *,
                         case=None, seconds=2., on_refusal=None, on_fallback=None,
                         tree=None, mixed_reserve=0., mixed_first=False):
    """Search for a checked residual patch or use the mixed-chart tracer."""
    def hybrid(deadline):
        try:
            return residual_trace.trace_connection(
                model, enumeration, original_rung, direction, case=case,
                seconds=deadline - perf_counter(), tree=tree)
        except residual_trace.TraceRefused as exc:
            if on_refusal is not None:
                on_refusal(exc)
            return None

    return trace_hybrid_first(
        model, enumeration, saddle, direction, original_rung, hybrid,
        seconds=seconds, on_fallback=on_fallback, tree=tree,
        mixed_reserve=mixed_reserve, mixed_first=mixed_first)


def trace_hybrid_first(model, enumeration, saddle, direction, original_rung, hybrid, *,
                       seconds=2., on_fallback=None, tree=None,
                       mixed_reserve=0., mixed_first=False):
    """Run both routes under one clock, with an optional chart preference.

    hybrid(deadline) returns checked continuation evidence or None on refusal.
    A successful mixed fallback returns a TraceResult.
    """
    deadline = perf_counter() + seconds

    def mixed_route():
        if saddle is None:
            raise mixed.TraceRefused("the hybrid refused without an identified source saddle")
        rung = tuple(tuple(map(Q, point)) for point in original_rung)
        return trace_with_fallback(model, enumeration, saddle, direction,
                                   on_fallback=on_fallback, deadline=deadline,
                                   expected_rung=rung, tree=tree)

    if mixed_first:
        try:
            result = mixed_route()
        except (mixed.TraceRefused, launch.LaunchRefused):
            if perf_counter() >= deadline:
                raise
            result = hybrid(deadline)
            if result is None:
                raise
    else:
        result = hybrid(deadline - mixed_reserve)
        if result is None and perf_counter() < deadline:
            result = mixed_route()
    if result is None or perf_counter() >= deadline:
        raise mixed.TraceRefused("the shared continuation deadline expired")
    return result


def trace_with_fallback(model, enumeration, saddle, direction, *, on_fallback=None,
                        deadline=None, expected_rung=None, tree=None):
    """Run the mixed tracer with an original-rung fallback before launch retry."""
    entrance = None

    def report(fallback):
        if on_fallback is not None:
            on_fallback(fallback)

    def entrance_fallback(witness, proposals):
        nonlocal entrance
        if proposals != _ENTRANCE_REFUSAL_PROPOSALS:
            return None
        attempt = Fallback("six_proposal_entrance", witness, proposals, 0)
        report(attempt)
        try:
            connection = trace_entrance(model, enumeration, saddle, direction, witness,
                                        deadline=deadline, tree=tree)
        except (mixed.TraceRefused, launch.LaunchRefused):
            return None
        entrance = attempt
        return connection

    try:
        connection = mixed.trace(
            model, enumeration, saddle, direction, proposals=256,
            close_pass_on_widening=True, entrance_fallback=entrance_fallback,
            deadline=deadline, expected_rung=expected_rung, tree=tree)
    except mixed.TraceRefused as exc:
        if exc.launch_witness is None:
            raise
        reason = "rung_widening" if isinstance(exc, mixed.RungWidened) else "refusal"
        fallback = Fallback(reason, exc.launch_witness, exc.proposals, exc.pieces)
        report(fallback)
        if reason == "refusal" and fallback.launch.narrowed:
            connection = _trace_bounded(
                model, enumeration, saddle, direction, _PhaseBudget(late=True, deadline=deadline),
                fallback.launch, tree=tree)
        else:
            connection = trace(model, enumeration, saddle, direction, launch_witness=fallback.launch,
                               deadline=deadline, tree=tree)
        return TraceResult(connection, fallback)
    return TraceResult(connection, entrance)


def partition_rung(rung, depth):
    """Bisect a closed rung without gaps, retaining its endpoint order."""
    if depth < 0:
        raise ValueError("partition depth must be nonnegative")
    if depth == 0:
        return (rung,)
    middle = midpoint(rung)
    return (*partition_rung((rung[0], middle), depth-1),
            *partition_rung((middle, rung[1]), depth-1))


def _fit(rung, chart, x, h, curve, field, checks, travel=None):
    # Bound the entire incoming segment. Offset the two walls independently
    # so a large outward slope on one side need not widen the other side.
    projected = project_rung(chart, rung, x, h)
    (s, _), (ss, _) = projected
    errors = controls(rung_deviation(projected, curve))
    padding = 8*Q(ulp(float(curve[0])))
    bottom = snap(min(errors)-padding, -1)
    top = snap(max(errors)+padding, 1)
    width = float(top-bottom)/2
    p0, p1, p2 = map(float, (*curve, 0, 0, 0)[:3])
    x0, h0 = map(float, (x, h))
    samples = tuple((t, x0+t*h0, p0+t*(p1+t*p2), p1+2*t*p2) for t in _SAMPLES)
    defect = max(abs(h0*field.slope(chart, at, y)-dy) for _, at, y, dy in samples)
    if max(s, ss) < Q(1, 4) and defect > max(.05*width, _GEOMETRIC_TOLERANCE*max(1., abs(p0))):
        return None

    low, high = map(float, (bottom, top))
    change_low = change_high = 0.
    try:
        for _ in range(4):
            change_low = min(h0*field.slope(chart, at, y+low+t*change_low)-dy
                             for t, at, y, dy in samples)
            change_high = max(h0*field.slope(chart, at, y+high+t*change_high)-dy
                              for t, at, y, dy in samples)
    except ArithmeticError:
        change_low = change_high = 0.
    if not isfinite(change_low) or not isfinite(change_high):
        return None
    if high+change_high <= low+change_low:
        average = (change_high+change_low)/2
        change_low = average+.75*width
        change_high = average-.75*width

    slack = max(width*1e-5, defect*.008, float(padding)*2)
    for extra in (slack, slack*4, width*.001, width*.006, width*.03, width*.15):
        end_low = snap(bottom+Q(change_low-extra), -1)
        end_high = snap(top+Q(change_high+extra), 1)
        fence = Fence.with_offsets(chart, x, h, curve,
                                   (bottom, end_low-bottom), (top, end_high-top))
        if checks.accepts(fence, rung, travel):
            return fence
    return None


def _axis_step(rung, previous, field, checks, budget):
    mid = midpoint(rung)
    speed = field.values(*map(float, mid))[:2]
    for chart in axis_charts(speed, previous):
        start, span, uncertainty = axis_entrance(chart, rung)
        y = mid[1-chart.dim]
        h = (min(_STEP, 2*previous.h) if previous is not None and previous.chart == chart
             else initial_axis_step(start, span, uncertainty))
        floor = axis_step_floor(start, span)
        if span:
            middle = chart.sign*mid[chart.dim]
            try:
                y += Q(field.slope(chart, float(middle), float(y)))*(start-middle)
            except ArithmeticError:
                pass
        for _ in range(20):
            if h <= floor or not budget.available():
                break
            candidate = propose_fence(rung, chart, start, y, h, field, checks, budget, _fit)
            if candidate is not None:
                return candidate
            h /= 2
    return None


def _directions(rung, mid, field):
    (a, b), (c, d) = rung
    fa, fb, *_ = field.values(*map(float, mid))
    ca, cb = b-d, c-a
    if float(ca)*fa+float(cb)*fb < 0:
        ca, cb = -ca, -cb
    if ca and cb:
        yield ca/abs(cb), 1 if cb > 0 else -1
    sa, sb = 1 if fa > 0 else -1, 1 if fb > 0 else -1
    magnitudes = tuple(map(Q, ("1", "1/2", "2", "1/4", "4", "1/8", "8", "16", "32", "1/32", "1/64")))
    for aa, bb in ((sa, sb), (-sa, sb), (sa, -sb)):
        for w in magnitudes:
            yield aa*w, bb


def _oblique_step(rung, field, checks, budget, cap):
    mid = midpoint(rung)
    (a, b), (c, d) = rung
    for weight, sign in dict.fromkeys(_directions(rung, mid, field)):
        if not budget.available():
            return None
        if checks.arc((a, c-a), (b, d-b), (("linear", weight, sign),)) != (1,):
            continue
        chart = Chart(1, sign, weight, mid)
        (x0, y0), (x1, y1) = sorted(chart.forward(*point) for point in rung)
        span = x1-x0
        try:
            y = (y0+y1)/2 - span*Q(field.slope(chart, 0., 0.))/2
        except ArithmeticError:
            continue
        plan = oblique.ObliqueTravelPlan(checks.model.alpha, checks.model.beta, weight, sign)
        travel = plan.positive_box
        if isinstance(budget, _PhaseBudget):
            travel = partial(budget.check_box, travel)
        h = max(4*span, cap)
        steps = [h/2**i for i in range(13) if h/2**i > span]
        if span:
            steps.extend(span*(1+Q(1, divisor)) for divisor in (4, 16, 256))
        for h in steps:
            for center in dict.fromkeys((y, y0)):
                if not budget.available():
                    return None
                candidate = propose_fence(rung, chart, x0, center, h, field, checks, budget, _fit, travel)
                if candidate is not None:
                    return candidate
    return None


def _continue(rung, fences, field, checks, budget, *, oblique_turns):
    while budget.available():
        if len(fences) < 3 or len(fences) % 8 == 0:
            fate = checks.capture(rung)
            if fate is not None:
                return rung, fate
        previous = fences[-1] if fences and not fences[-1].chart.weight else None
        fence = _axis_step(rung, previous, field, checks, budget)
        if fence is None or fence.h < Q(1, 2**22):
            if not oblique_turns:
                break
            fence = _oblique_step(rung, field, checks, budget, _TURN_STEP)
            if fence is None or fence.h < Q(1, 2**22):
                break
        fences.append(fence)
        rung = fence.exit_rung()
    return rung, None


def trace(model, enumeration, saddle, direction, *, seconds=2., proposals=_CLOSE_CAP,
          launch_witness=None, deadline=None, tree=None):
    """Check the same selected launch rung using tight continuation proposals."""
    budget = mixed._Budget(seconds, proposals, deadline=deadline)
    return _trace(model, enumeration, saddle, direction, budget, launch_witness, tree=tree)


def trace_entrance(model, enumeration, saddle, direction, launch_witness, *,
                   deadline=None, tree=None):
    """Check the original launch rung with the entrance work allowances."""
    if launch_witness is None or launch_witness.narrowed:
        raise ValueError("entrance continuation requires the original launch witness")
    budget = _PhaseBudget(late=False, deadline=deadline)
    return _trace_bounded(model, enumeration, saddle, direction, budget, launch_witness, tree=tree)


def _trace_bounded(model, enumeration, saddle, direction, budget, launch_witness, *, tree=None):
    try:
        return _trace(model, enumeration, saddle, direction, budget, launch_witness, tree=tree)
    except _WorkLimitReached as exc:
        raise mixed.TraceRefused(str(exc), narrowed=launch_witness.narrowed, launch_witness=launch_witness,
                                 proposals=budget.proposals) from exc


def _trace(model, enumeration, saddle, direction, budget, launch_witness, *, tree=None):
    if not enumeration.morse or not enumeration.psi_positive:
        raise mixed.TraceRefused("close-pass replay requires a Morse inventory")
    checks = mixed._Checks(model, enumeration, tree=tree)
    field = mixed._Field(model)
    if launch_witness is None:
        witness, _ = launch.first_fence_with_launch_retry(
            model, enumeration, saddle, direction,
            lambda rung: mixed._axis_step(rung, None, field, checks, budget),
            available=budget.available,
        )
    else:
        witness = _recheck_launch(model, enumeration, saddle, direction, launch_witness,
                                  available=budget.available)
    rung = witness.rung
    fences = []
    target_width_squared = width_squared(rung)/36
    while budget.available() and width_squared(rung) > target_width_squared:
        fence = _oblique_step(rung, field, checks, budget, _STEP)
        if fence is None:
            break
        fences.append(fence)
        rung = fence.exit_rung()
    phase_budget = budget if isinstance(budget, _PhaseBudget) else None
    if phase_budget is not None:
        phase_budget.start_whole_axis()
    rung, fate = _continue(rung, fences, field, checks, budget, oblique_turns=False)
    if fate is not None:
        return mixed.Connection(witness, tuple(fences), *fate, budget.proposals)
    if phase_budget is not None:
        phase_budget.check_proposal_limit()

    minimum = None
    parts = partition_rung(rung, _PARTITION_DEPTH)
    checked_tails = {}
    # Check both ends before the interior. Different endpoint-side captures
    # rule out a common minimum for the entire checked rung.
    for index in (len(parts) - 1, *range(len(parts) - 1)):
        if phase_budget is not None:
            phase_budget.start_subsegment()
        tail = []
        _, fate = _continue(parts[index], tail, field, checks, budget, oblique_turns=True)
        if fate is None:
            if phase_budget is not None:
                phase_budget.check_proposal_limit()
            raise mixed.TraceRefused("a subsegment of the stalled rung did not reach capture",
                                     narrowed=witness.narrowed, pieces=len(fences),
                                     proposals=budget.proposals)
        level, target = fate
        if minimum is None:
            minimum = target
        elif target != minimum:
            raise mixed.TraceRefused("subsegments of the stalled rung reached different minima",
                                     narrowed=witness.narrowed, pieces=len(fences),
                                     proposals=budget.proposals)
        checked_tails[index] = Tail(tuple(tail), level)
    tails = tuple(checked_tails[index] for index in range(len(parts)))
    return PartitionedConnection(witness, tuple(fences), max(t.level for t in tails),
                                 minimum, budget.proposals, tails, _PARTITION_DEPTH)


def _recheck_launch(model, enumeration, saddle, direction, launch_witness, *,
                    available=lambda: True):
    witness, _ = launch.first_fence_with_launch_retry(
        model, enumeration, saddle, direction,
        lambda rung: True if rung == launch_witness.rung else None,
        available=available,
    )
    if witness != launch_witness:
        raise mixed.TraceRefused("the checked launch witness changed")
    return witness


def replay(model, enumeration, saddle, direction, connection, *, tree=None):
    """Recheck the original launch and all subsegments using Spong's exact checks."""
    if not isinstance(connection, PartitionedConnection):
        return mixed.replay(model, enumeration, saddle, direction, connection, tree=tree)
    count = len(connection.tails)
    if (connection.split_depth < 1 or count.bit_length() != connection.split_depth + 1
            or count != 1 << connection.split_depth):
        raise mixed.TraceRefused("the continuation does not cover the whole split rung")
    witness = _recheck_launch(model, enumeration, saddle, direction, connection.launch)
    checks = mixed._Checks(model, enumeration, tree=tree)

    def follow(fences, rung):
        for fence in fences:
            if not checks.accepts(fence, rung):
                raise mixed.TraceRefused("fence replay refused")
            rung = fence.exit_rung()
        return rung

    split = follow(connection.fences, witness.rung)
    parts = partition_rung(split, connection.split_depth)
    for part, tail in zip(parts, connection.tails, strict=True):
        if checks.capture(follow(tail.fences, part)) != (tail.level, connection.minimum):
            raise mixed.TraceRefused("a subsegment's capture replay refused")
    return enumeration.points[connection.minimum]
