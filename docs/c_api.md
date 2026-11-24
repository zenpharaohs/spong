# Native core and frontend contract

SPONG has one computational implementation and multiple adapters.  Python,
MATLAB, command-line tools, and mobile applications must not reproduce
qualification thresholds or terminal-state logic.

The public C99 ABI begins in `include/spong/spong_resolution.h`.  The
resolution-policy portion is:

- allocation-free and exception-free;
- expressed with fixed-width fields;
- versioned by `SPONG_ABI_VERSION` and `spong_abi_version()`;
- usable as a static or shared library;
- independent of Python and NumPy; and
- covered by a standalone C executable in addition to Python parity tests.

The terminal values are stable:

```c
SPONG_CERTIFIED_NON_MORSE
SPONG_MORSE_NUMERICALLY_UNRESOLVED
SPONG_CERTIFIED_PORTRAIT
```

`spong_resolution_preflight` applies the common numerical admission policy.
`spong_resolution_finalize` maps the a-posteriori geometry certificate to the
same terminal result.  The reason mask preserves every simultaneous refusal
while `primary_reason` gives frontends a deterministic headline.

Exact real-root analysis is exposed by `include/spong/spong_exact.h`.
Multiprecision is presently supplied by GMP behind that SPONG-owned ABI; GMP
objects and limb layouts never cross the boundary.  Polynomial coefficients
cross as canonical decimal integers, so MATLAB, Python, Swift, and a future
alternative multiprecision backend see the same representation.

`spong_sturm_analyze_decimal` returns:

- the distinct real-root count;
- the number of real roots of \(\gcd(p,p')\), which is the exact real
  non-Morse test;
- input and squarefree degrees; and
- PRS steps, chain size, and peak coefficient bits.

Caller-supplied bit, chain-size, and PRS-step ceilings turn excessive exact
work into `SPONG_EXACT_WORK_LIMIT`; no result is silently truncated.
The decimal input is screened against the bit ceiling before GMP parsing, and
every rational polynomial produced during division is observed—not only the
final primitive chain—so temporary coefficient swell is part of the recorded
peak.

For repeated bounded queries, `spong_sturm_plan_create_decimal` constructs one
opaque, persistent squarefree Sturm chain.  `spong_sturm_plan_count` then
counts roots on exact rational intervals with the convention `(lower, upper]`;
a null lower or upper numerator denotes the corresponding infinity.  Plan
ownership never crosses into GMP: callers release it with
`spong_sturm_plan_destroy`.

`spong_sturm_plan_isolate` uses the same persistent chain to isolate every
distinct real root.  Its explicit work policy independently bounds:

- subdivision nodes;
- puncture halvings around an exact rational root;
- rational endpoint bit length; and
- output interval count.

It returns exact decimal numerator/denominator strings and never returns a
partial list on refusal.  The library owns this memory, so every frontend must
release it with `spong_root_intervals_destroy`; this is required in particular
when the core is a Windows DLL.  The isolator uses an iterative stack rather
than C recursion, and certifies that a puncture contains exactly the rational
root it removes before continuing on either side.

`spong_sturm_plan_refine` validates a one-root interval and bisects it to an
exact rational relative-width target.  Bisection count and endpoint bit length
have independent limits.  `spong_sturm_plan_sign_at` evaluates the sign of the
original polynomial retained by the plan—not its squarefree reduction—so
multiplicity and global-sign information are preserved for interval
certificates.

`spong_sturm_plan_sign_polynomial_at_root` certifies the sign of a second
integer polynomial at the unique algebraic root in an isolating interval.
Exact Horner interval arithmetic and direct root bisection are fused in GMP;
the policy bounds both bisections and endpoint growth.  If the query may share
the algebraic root, the result is explicitly unresolved instead of assigning a
sign.  This fused path also avoids a historical frontend refinement stall in
which a relative-width request could already exceed a symmetric interval.

The production Python path delegates unbounded counts, bounded rational
counts, root isolation, refinement, and interval-sign evaluation to this C
implementation.  It caches the persistent plan by primitive integer
polynomial.  The original Fraction/bigint implementations remain independent
differential oracles.

An installed package exposes `spong-validate-native`.  The command exercises
this differential boundary on seeded mundane random inputs, targeted
close/far/repeated-root families, and the complete named zoo.  It emits the
versioned `spong-native-validation-v1` JSON format when requested and exits
nonzero if any case disagrees.  Parallel execution is used when available and
falls back explicitly to serial execution on restricted hosts.  For a quick
loader/ABI smoke test, use:

```sh
spong-validate-native --no-zoo --mundane 16 \
  --targeted-per-exponent 4 --output validation.json
```

GMP's limb allocator is process-global and does not provide a recoverable
per-operation out-of-memory return.  SPONG therefore admits exact work using
conservative bit/chain/step ceilings before relying on GMP allocation.
Array-allocation failures in SPONG itself are returned explicitly.  Replacing
the multiprecision backend later does not alter the public ABI.

Build and test the frontend-independent library with:

```sh
cmake -S . -B build-c -DSPONG_BUILD_C_TESTS=ON
cmake --build build-c
ctest --test-dir build-c --output-on-failure
```

Set `SPONG_BUILD_SHARED=ON` for a dynamic library.  MATLAB MEX may link either
form; Apple and Android application builds normally consume the static target.
Cross builds must supply GMP through `GMP_INCLUDE_DIR` and `GMP_LIBRARY`;
Python builds may set `SPONG_GMP_PREFIX`.

Global contact certification begins in
`include/spong/spong_topology.h`.  `spong_contact_scan_create` builds the same
balanced bounding-volume hierarchy used by the Python oracle, while
`spong_contact_scan_next` streams transverse and FP64-ambiguous segment events
without allocating a potentially enormous result list.  Pair scans compare
two invariant manifolds; self scans visit every nonadjacent segment pair once.
`spong_contact_scan_discharge_monotone` makes a self scan omit ambiguous
contacts whose subarc is strictly monotone in a coordinate, which cannot meet.
The caller retains the packed `(a,b)` arrays until
`spong_contact_scan_destroy` and can stop immediately when its event budget is
exhausted.  The standalone C test and randomized Python differential test
exercise the same orientation, proximity, and intersection-point formulas.
`spong_topology_decide` reduces branch identities and counts, work budgets,
contacts, and endpoint-certificate counts to the common status and deterministic
refusal reason. Each exact saddle index must have exactly one stable and one
unstable half-branch in each orientation. Duplicate, missing, or invalid slots
refuse with `branch_inventory_incomplete`, even when aggregate counts agree.
This state machine is separately compared against the Python oracle.

ABI 13 adds `spong_polynomial_gcd_decimal` and `spong_polynomial_gcd_free`: the
primitive integer gcd of two integer polynomials, with `_poly._gcd_poly_python`
as its differential oracle.

ABI 11 extends `spong_topology_analysis` with a required `branch_identities`
pointer (one `spong_branch_identity` per branch). Topology callers must rebuild
against this header and populate that field; a null pointer cannot certify a
nonempty inventory. The caller must bind identities to the launch geometry.
The portrait frontend matches the actual prefix to the enumerated local stub
and checks the two launches against a common loss level, below the algebraic
saddle value for unstable branches and above it for stable branches. Exact
sign brackets and rational chord boxes establish opposing sides in `b` or
`y=A*a-B`; these witnesses are reported in `branch_inventory.launch_sections`.
This establishes separation of the supplied launch polylines, not a validated
enclosure of their global continuations. Resolution enum values are unchanged.

Batched geometric measurements are exposed by
`include/spong/spong_geometry.h`.  `spong_curve_diagnostics` evaluates the
angle-energy certificate and its complementary unresolved-tail backbone
residual in one pass over a packed polyline.  The C implementation explicitly
uses the same separate binary64 multiply/add rounding as the NumPy oracle;
this matters on the high-cancellation tails for which the diagnostic measures
its own evaluation floor.  The scalar Python implementations remain
differential oracles rather than production loops.

`spong_level_normal_reference` independently evaluates each chord's normalized
level-normal misalignment and directed loss change using exact GMP rational
arithmetic. It accepts exact A/B coefficients and binary64 endpoints; midpoint
construction, polynomial derivatives, signs, and the squared-sine ratio are
exact before the ratio is rounded for display. Every chord gets a status,
including nonfinite points, repeated points, and stationary midpoints. The
Python adapter is `spong.credibility.level_normal_reference`. This reference
measurement is for calibration and exceptional arithmetic scrutiny, not a
production acceptance threshold; chord curvature and stiff coordinate
representation still require appropriate treatment. See
[portrait_credibility.md](portrait_credibility.md).

`spong_local_solve2`, in `include/spong/spong_local.h`, is the allocation-free
binary64 solver for local 2x2 systems. It row-equilibrates, selects a partial
pivot, eliminates with FMA, and back-substitutes before checking each original
equilibrated equation's relative backward error. It retains the local scaled
pivot-product admission threshold of 1e-12 and refuses nonfinite or unresolved
systems without modifying the output. The Python `_solve2` is only an adapter.
This replaces independent Cramer quotients, which lost the stiff equation in
the manifold recurrence at `dead-neuron-far-saddle-d3`. A backward-error check
does not establish forward accuracy or certify a manifold.

High-precision near-critical chart composition is exposed by
`include/spong/spong_local.h`.  `spong_poincare_pullback_decimal` forms
`adj(DT) F(T(z))` for the selected quadratic Poincaré map in GMP floating
arithmetic, restores the structural critical point and diagonal linear part,
and rounds the completed coefficient array to binary64 once.  Decimal spectral
data cross as strings, while the map coefficients cross as the exact doubles
that will map the resulting curve.  The production path uses at least 192 bits
and is differentially checked against the retained Decimal implementation.

`spong_poincare_graph_proposal` is the frontend-neutral floating Hadamard
fixed point.  It consumes a `spong_jet`, exact binary64 frame/map values, and
caller-owned output arrays.  It is proposal data only.

The load-bearing local entry point is `spong_local_launch_decimal` in
`spong_smale.h`.  It consumes the original exact rational loss pencil, a
critical-root interval, exact dyadic frame/map, and fixed work budgets.  The
GMP kernel independently checks that the interval contains one simple `B`- or
`N`-root, reconstructs the centered and transformed interval field, proves a
linear invariant cone and its Frobenius graph cone, and cuts an exact regular
one-sheet loss section.  It also attempts a regular fixed-`b` section directly
from the Frobenius cone, without making a floating graph load-bearing.  It
returns exact margins, section rectangles, and bounded work counters.  The
Python/Fraction implementation remains the differential oracle.

The first global exact-holonomy entry point is now exposed by
`include/spong/spong_smale.h`.
`spong_b_parameter_handoff_decimal` accepts the exact rational loss pencil,
a proposed monotone centreline, a fixed-`b` launch interval, a target loss,
and explicit work ceilings.  The proposal carries no proof: the GMP kernel
reconstructs every affine face, proves full-slab regularity and both Nagumo
inequalities, checks `N=A'B-2B'A`, and projects the first strictly bracketing
slab onto the exact target fibre.  It returns owned decimal rational endpoints,
exact minimum margins, stable integer status/reason codes, and work counters;
`spong_b_parameter_result_destroy` releases all output memory.  Work-limit and
arithmetic refusals escape immediately, while ordinary interval overestimation
may trigger bounded slab subdivision.  The independent Python implementation
remains the differential oracle.  This entry point introduces ABI version 6;
the native Poincare proposal and local launch proof introduce ABI version 7.

`spong_sheet_flow_tube_decimal` is the ordinary complementary chart.  It
first projects a supplied `(b,y)` launch rectangle onto one exact regular
loss sheet, then validates the scalar tube `b=b(level)` through a proposed
centreline.  The GMP kernel reconstructs the square-root sheet, checks the
entire correlated slab domain and both affine lateral faces, and returns the
terminal fibre rectangle with exact minimum margins.  This entry point
introduces ABI version 8.

This does not by itself make the portrait-wide Smale path production-ready.
The Python portrait-wide orchestrator and its final incidence reduction must
still cross a frontend-neutral backend boundary.  The old piecewise graph and
two-coordinate rescues are explicitly development-only and disabled by
default.  `spong.smale` reports this boundary explicitly.

Two-dimensional Gauss--Legendre collocation on the loss field is exposed by
`include/spong/spong_gauss2.h`.  `spong_field` is the plain-array view of
the eight ascending coefficient arrays and the loss constant (layout
identical to `spong_continue_field`); `spong_irk2_step` takes one implicit
Gauss--Legendre step of order 4, 6 or 8 on any `spong_vec_fj` field with the
damped Newton stage solve and the equilibrated, backward-error-certified
small dense solve, and `spong_normalized_step` / `spong_potential_step` are
the unit-speed and constant-potential-rate fields on the loss.  Loss,
gradient and Hessian evaluation are provided alongside.  These bodies were
relocated verbatim from the CPython extension (the goldens are bit-identical
across the move); the extension's `Kernel.normalized_step`,
`Kernel.potential_step` and the `LocalKernel` steps are now thin adapters.
A standalone C test exercises the steps on analytic fields.  This is the
stepper the potential-rate segment entry point (below) is built on.

The three constant-potential-rate phases of chart continuation are exposed
as one entry point by `include/spong/spong_potential.h`.
`spong_potential_rate_segment` runs a `spong_potential_request` in one of
three modes -- `SPONG_POT_PREFIX` (descent toward one target minimum),
`SPONG_POT_LEVEL_EVENT` (descent to the next candidate level, with capture
against a target list) or `SPONG_POT_ASCENT` (ascent to the box boundary) --
on a `spong_field`, with the target and critical-point lists as packed
`(a,b)` arrays, the box, the retry budgets and the step-fraction and
primary-order policy constants passed in explicitly, so the library holds no
tunables of its own.  Vertices are written to a caller-supplied packed
buffer; when it overflows the call returns `SPONG_POT_NEED_CAPACITY` with the
exact count required in `n_points`, and the caller regrows and retries.  The
`spong_potential_result` carries the terminal condition (the same eight
terms the Python loops report, `SPONG_POT_NEAR_TARGET` through
`SPONG_POT_UNAVAILABLE`), the endpoint, the captured target and event level,
and every counter of the phase's diagnostics -- accepted, rejected,
critical-capped and arclength steps, GL8 attempts and acceptances, and the
maximal Richardson and interpolation errors -- so the extension's engine
diagnostics are assembled without recomputation.  The GIL is released for
the whole segment.

Prefix requests may additionally enable an explicitly bounded proper-time
clock.  Between `clock_start_level` and `clock_stop_level`, potential-rate
steps integrate the unnormalized gradient-flow time from the same accepted
Gauss collocation stages; normalized-arclength rescue steps integrate
`1/|grad L|` at their stages.  Full-step versus two-half-step quadrature is
accepted against independent `clock_atol` and `clock_rtol` tolerances and the
result reports the elapsed `tau`, accepted clock steps and rejections, and
the maximal accepted error and error ratio.  Both loss boundaries are step
events rather than a posteriori polyline interpolation.  If the prefix hands
off before the lower boundary, `spong_centered_arrival` carries the window
through its centered raw-gradient phase, whose independent variable is
already proper time.  The feature is off by default, and its extra stage
work and event-localization steps therefore cannot perturb ordinary portrait
vertices or corpus parity.

Parity is defined by `tests/corpus/potential_rate.json`, recorded by
`scripts/potential_corpus.py` from the requests the phases receive during
ordinary zoo portraits and the answers the Python loops give; the check and
`tests/test_potential_parity.py` demand that both the Python oracle and the
C entry point reproduce every vertex, endpoint, term and counter to the
last bit.  This is meaningful only under the shared-arithmetic doctrine now
in force: the oracle loops (`charts._potential_rate_*_python`, the
executable specification) evaluate the loss, gradient and Hessian through
`Kernel.loss`, `Kernel.gradient` and `Kernel.hessian` -- the library's
Horner kernels, the arithmetic the segment uses -- rather than the model's
range-guarded evaluators, and the curvature cap is written out scalar by
scalar rather than through a small NumPy product.  The comparison therefore
judges loop logic, not evaluator ulps.  Both doctrine changes alter the
specification itself, not just the port, and may move goldens; such drift
is engine-agnostic by construction and is re-recorded, not chased.

The centered critical-point jet is exposed by `include/spong/spong_jet.h`.
`spong_jet` is the plain-array view of the translated finite gradient (two
components, rows of ascending coefficient arrays in `db` indexed by the
power of `da`); `spong_jet_poly` evaluates gradient and Hessian by the
nested Horner relocated verbatim from the extension's `LocalKernel`,
`spong_jet_raw_fj` / `spong_jet_normalized_fj` are the unnormalized and
unit-speed centered flows for `spong_irk2_step`, and `spong_jet_raw_step` /
`spong_jet_normalized_step` take one Gauss--Legendre step of each.  These
compile with the platform's default contraction and must stay so: the
Python oracle reaches them through `LocalKernel`, so what they compute is
the specification.  `spong_jet_potential` is the exception -- it mirrors
`LocalJet.potential`, a pure-Python evaluator, in its operation order with
contraction off (per-function, since the file is otherwise fused), and
`LocalJet.potential` now dispatches to it.  `LocalKernel` is an adapter
over this struct; its curve field and graph fixed point remain in the
extension until their scalar steppers move.

The centered raw arrival is exposed by `include/spong/spong_arrival.h`.
`spong_centered_arrival` finishes a known connection with the regular
target-centered gradient flow: from a `spong_arrival_request` (start,
target, jet centre, the least and greatest Hessian eigenvalues, capture
radius, step budget, the turn-rejection cosine and the primary order) it
runs the two-half-step raw flow with Richardson control, potential descent,
turn rejection and segment capture exactly as
`charts._centered_raw_arrival_python`, the executable specification, and
returns the terminal condition (`SPONG_ARR_CAPTURE` through
`SPONG_ARR_UNAVAILABLE`), the endpoint and every counter of the phase's
`centered_arrival` diagnostics, with the same caller-grown vertex buffer
protocol as the potential-rate segment.  The turn-rejection cosine crosses
as a request field because it is a transcendental the caller computes and
the library must not re-derive with a different rounding.  The file is
contract-off throughout, as `spong_potential.c` is.  Parity is defined by
`tests/corpus/centered_arrival.json` (`scripts/arrival_corpus.py`,
`tests/test_arrival_parity.py`), each entry identifying its jet by the
target's coordinates; the oracle's turn cosine is now written scalar by
scalar rather than as a NumPy dot product, which may fuse.

## Migration boundary

The present production geometry kernels are already written in C, but some are
still hosted inside the CPython extension type in `src/spong/_native.c`.
Migration proceeds by moving computation—not translating it—into `src/c`:

1. resolution policy and terminal states;
2. binary64 qualification and small exact matrix calculus;
3. GL4/GL6/GL8 and dense collocation;
4. local Poincaré/graph-transform charts;
5. global continuation and topology ledger (the streaming BVH contact kernel,
   batched curve diagnostics, and certificate state machine are native;
   endpoint-proof orchestration and ledger assembly remain); and
6. exact rational polynomial/Sturm analysis through a portable multiprecision
   backend.

The Python implementations remain parity oracles during migration.  A migrated
operation is complete only when the Python, standalone C, and extension-binding
tests agree.  Frontend presentation and serialization may remain in their host
languages; mathematical decisions and numerical work may not.

## Numerical rheostat proposals (ABI 10)

`spong_rheostat.h` exposes an opaque C99/GMP context with exact rational model
inputs and verified saddle intervals, numerical section evaluation with
Lambda sensitivities, safeguarded wall location, and bounded legacy-bracket
repair. Its results are explicitly numerical proposals, never certification
verdicts. Arithmetic guards, root/stage stopping rules, and refusal statuses
are native; Python only marshals the interface. See `wall_native.md` for
precision, work policies, evidence semantics, and the convergence study.


`spong_rheostat_pair.h` adds bounded simultaneous location of two numerical
connection gaps in Lambda and an affine-G coefficient parameter. It owns
finite-difference refinement, conditioning checks, line search and convergence.
`spong_section.h` adds GL8 loss-section event tracing with step comparison,
bracketed fractional integration and explicit refusals. Both have standalone
C tests and Python binding tests. Neither API produces a topology certificate.

## Observational trajectory records

The additive `spong_continue_curve_recorded`,
`spong_potential_rate_segment_recorded`, `spong_centered_arrival_recorded`,
`spong_field_step_recorded` and `spong_irk2_step_recorded` APIs retain accepted
smooth representations. Existing entry points and result structs are unchanged.
See [native_trace.md](native_trace.md) for schema 1, ownership, allocation failure,
rescue/trim semantics and the experimental independent checker. ABI 11 is
unchanged; no new production qualification threshold is introduced.

## Analytic minimum arrival proposals

`include/spong/spong_analytic_arrival.h` exposes an additive C99 API:

- `spong_arrival_chart_create` builds an immutable minimum-entry chart from
  exact rational gradient/Hessian strings and high-precision decimal spectral
  data. Order is 2–12 and precision is 50–100 decimal digits.
- `spong_arrival_chart_match` matches both incoming modal amplitudes and
  returns exponent/coefficient strings, sampling parameters, points and the
  analytic endpoint representation. It takes rational center strings so the
  translation is performed before any binary64 rounding.
- `spong_arrival_chart_destroy` and `spong_analytic_arrival_destroy` release
  owned resources. The caller initializes requests; result structs are zeroed
  by the functions. Failed creation sets the chart pointer to NULL. A match
  failure destroys and zeroes its partial result.

The chart is immutable and can be shared across threads; matches allocate
their own scratch space. All numerical construction, amplitude matching and
display evaluation runs in the C core with GMP and per-object precision.
No Python or new arithmetic library is required by the C API. Public structs
do not expose GMP objects. Strings in returned results use ordinary malloc
ownership through the destroy function; callers must not free individual
members and then destroy the result again.

The nonresonant Poincare / slow-Frobenius proposal retains the stiffness
mode switch at 1e4. Its native divisor
policy is now `componentwise-v1`: each modal gap is divided by the sum of
the two positive terms being subtracted. It must exceed `10**(20-p)` for
requested decimal precision `p`. This reserves 20 digits against spectral
cancellation without comparing a slow divisor against the unrelated fast
scale. Zero modal gaps remain unsupported.

Working precision adds the estimated spectral condition's binary exponent
to `ceil(p*log2(10))+64`, plus two norm-conversion guard bits, with a 4096-bit
budget cap. Each symmetric homological system uses row equilibration and
partial pivoting. Its original-system componentwise backward error and
infinity-norm condition produce a forward-error indicator, required to be
at most 1e-20. These are floating numerical indicators, not interval bounds.
`SPONG_ARRIVAL_PRECISION` (-6) reports insufficient declared spectral
precision or working-bit budget; `SPONG_ARRIVAL_SOLVE` (-7) reports an
unresolved homological solve. Existing explicit errors remain available.

`spong_arrival_chart_inspect` returns owned conditioning strings and the
budgeted `working_bits` through `spong_arrival_conditioning`; GMP may round
allocated precision upward. Release them with
`spong_arrival_conditioning_destroy`. Existing request/result layouts are
unchanged. The existing `divisor_margin` field now denotes the minimum
componentwise relative gap, rather than the former globally scaled margin.
Python evidence exports these diagnostics under `conditioning`.

Matching now uses condition-checked, pivoted Jacobian solves. A failed
24-update fast path restarts a bounded damped inverse continuation from the
chart origin to the original entry. The additive
`spong_arrival_chart_match_inspect` API returns per-call diagnostics through
`spong_arrival_matching`; release its strings with
`spong_arrival_matching_destroy`, including on refusal. The original match
API and result layout remain available unchanged. Python records diagnostics
under `matching`, also attached to refusal exceptions. See
`docs/conditioned_arrival_matching.md` for work limits and evidence scope.

No resonant or Hadamard arrival fallback is introduced. The Python reference
constructor retains its historical guard, so native admissions can now
exceed its accepted set. The independent sampled geometry and endpoint
checker still scrutinizes every proposed representation against the original
model. See `docs/conditioned_analytic_arrival.md` for qualification and limits.

The returned point array includes the target as an analytic endpoint, not a
finite chord. Its final parameter is implicit infinity (the Python adapter
uses None). Parameters are valid only for the preceding `point_count-1`
points. Display evaluation uses a scaled Taylor exponential; negligible fast
terms beyond argument 10000 may round to zero, with coefficient magnitude
restricted below 2^3320. Retained coefficient/exponent evidence is not
tail-truncated. Neither successful C return nor these displayed vertices is
a certificate or a uniform error bound.

Python exposes the checked path through
`portrait.compute(..., arrival_policy='checked_native')` and
`portrait.certified_compute(..., arrival_policy='checked_native')`.
`arrival_series.refine_capture` uses checked native proposals by default;
`backend='python'` retains the original unchecked experimental oracle.
The bounded Python cache retains at most 128 immutable native charts keyed by
all exact/spectral construction inputs. The frontend-independent C API lets
other callers own and reuse their charts directly.

Checked dispatch preserves the original prefix, checks geometry and minimum
attachment independently, and clears inherited branch certificates. A refused
terminal proposal becomes `abort_analytic_arrival` with its reason and proposed
target retained in diagnostics. The unaccepted terminal chord is removed, and
the topology audit refuses that aborted branch. Whole-portrait defaults remain
`arrival_policy='legacy'` while entry-region/fallback coverage is developed;
this mode does not promote the experimental sampled policy to certification.

The checked Python path can also retain a recorded native raw-flow prefix
before a later analytic entry. `native_arrival.checked_path` orchestrates the
existing native APIs and returns both trajectory pieces only after independent
prefix, tail, attachment and join checks. No C ABI changes are needed for this
handoff. The original incoming anchor is preserved exactly; the raw capture
connector is excluded. See `docs/checked_arrival_handoff.md` for bounded search,
evidence transport and qualification.

### Resolution-aware arrival bridge

`spong_centered_arrival_bridge_recorded` is an opt-in alternative to the
legacy centered arrival. It requires recording, disabled clock mode, and a
`spong_arrival_bridge_diagnostics` output. It preserves the incoming vertex,
uses exact rounded-jet potential comparisons for ambiguous loss changes,
and probes bounded larger steps when both orders produce no movement.
Existing arrival request/result layouts and entry points are unchanged.
The retained trace still requires independent original-model geometry checks;
this API does not certify an arrival. See `native_arrival_bridge.md` for
policy bounds, counter meanings, and validation.


### Experimental precision-aware stiff bridge

`spong_precision_bridge` accepts an exact rational gradient translated around
the original input, spectral-rate strings and bounded precision/step requests.
It runs a GMP Radau-IIA solver and exports owned decimal cubic coefficients;
release them with `spong_precision_bridge_destroy`. All exported paths remain
proposals requiring independent original-model checks.

`spong_arrival_chart_match_exact_inspect` adds exact rational entry coordinates
to analytic inverse matching; the binary64 start supplies display coordinates.
Existing match APIs retain their original behavior. See
`precision_native_bridge.md` for construction bounds, experimental scope,
and complete qualification results.

## Exact fence tests

`include/spong/spong_fence.h` (`src/c/spong_fence_gmp.c`) is an additive C99/GMP
API for the one question a fence asks: does a univariate polynomial have one
strict sign on \([0,1]\)?  A fence piece is a polynomial arc
\(p(s) = (a(s), b(s))\) with rational coefficients; an orbit of the descent
field \(F = -\nabla L\) cannot leave a region through a piece that the field
crosses inward, and "inward along the whole piece" is such a sign.

- `spong_fence_plan_create_decimal` holds \(A\), \(B\) and their first two
  derivatives as integer numerators over one denominator each.
- `spong_fence_plan_arc_signs_decimal` composes the field with an arc and
  returns the signs of the requested forms: `CROSS` \(p' \times F\), `DOT`
  \(p' \cdot F\), `LINEAR` \(w \cdot F\), `CONE` \((w\cdot F)^2 - k\,(u\cdot F)^2\)
  with \(u\) the quarter turn of \(w\).
- `spong_fence_plan_hermite_signs` does `CROSS` and `DOT` for the cubic Hermite
  arc through eight binary64 values, taken exactly.
- `spong_polynomial_sign_unit_decimal` is the sign of a plain rational
  polynomial.
- `spong_fence_plan_launch_block` decides the conditions of a launch block at a
  saddle (convexity, the saddle strictly inside, the edge signs, the cone
  condition by interval arithmetic with Bernstein ranges over pieces of the
  block), in that order, stopping at the first one not shown.
- `spong_fence_plan_graph_cell` builds one cell of a graph chart in rational
  arithmetic from binary64 data taken exactly (the cubic through two trace
  vertices, a linear half-width, the candidates in a fixed order) and tests
  its two fences and two rungs.  The half-width a cell leaves is a rational
  with a large denominator; it stays in a `spong_fence_width` and is read by
  the next cell of the same chart.  What defines the proved cell exactly (the
  two slopes, and the rationals `t_in`, `e_in`, `e_out`) is left in a
  `spong_graph_record` when one is passed.

Denominators are cleared once and everything after is integer arithmetic.  The
sign is read from Bernstein coefficients: all of one sign decides, a zero or a
sign change between the two end values decides (no strict sign), otherwise the
interval is halved by de Casteljau's rule to a caller-set depth.  A piece still
undecided there is reported `resolved = 0`; a launch-block entry that is not
shown is reported 0, which means "not shown" and never "false".  No tolerance
goes in and no magnitude comes out, except the upper bound of \(|F|^2\) on a
block, which is rounded up.

Rationals cross as decimal numerator and positive denominator texts; binary64
values cross as doubles and are converted exactly.  A plan is not modified by
queries, so one plan serves concurrent callers.  The Python binding is
`spong._native.FencePlan` (`hermite`, `arc`, `launch_block`, `graph_cell`,
`stats`) and `spong._native.polynomial_sign_unit`.

Qualification: `tests/c/test_spong_fence.c` (C ABI) and
`tests/test_native_fence.py`, which keeps a `fractions.Fraction` reference for
every entry point and requires identical answers, "no strict sign" and
"unresolved" included.  The first users are `scripts/fan_ladder.py` and
`scripts/launch_block.py`; they report and certify nothing.  Existing entry
points and layouts are unchanged.

## Fence proposals and the ladder

`include/spong/spong_ladder.h` (`src/c/spong_ladder.c`) proposes the fences the
exact tests decide, and runs them along a traced branch.  It is additive and
binary64 throughout; it decides nothing about the flow.

- `spong_fan_cell_propose`: one cell of an integration fan.  Each of two wall
  vertices is carried to the next loss level by `spong_potential_step` (2, 8
  or 32 substeps, a substep halved where the field turns or the speed changes
  too much), the path is opened outward by an angle and joined by cubic
  Hermite arcs, and every arc goes to `spong_fence_plan_hermite_signs`.
- `spong_graph_cell_propose`: the binary64 part of a graph cell, namely the
  slopes proposed at its two vertices (the field's own, and that of the curve
  the branch is slaved to); the construction and the tests are
  `spong_fence_plan_graph_cell`.
- `spong_ladder_create`, `spong_ladder_advance`, `spong_ladder_summarize`,
  `spong_ladder_get_run`, `spong_ladder_get_break`, `spong_ladder_destroy`:
  the ladder over a trace.  In each cell it tries the fan, then the graph
  chart (halving a failed span at the trace's own vertices), then the fan
  again from the graph cell's exit; when all fail the cell is recorded as a
  break and the next cell starts from a new seed.  `advance` attempts a given
  number of cells, so the budget of time stays with the caller.
- `spong_ladder_get_piece`: what the ladder accepted, in the order of the
  flow.  A proved cell is one fan piece (two walls of Hermite arcs, eight
  doubles an arc) or one or more graph pieces (chart, two vertices, two
  slopes, `t_in`, `e_in`, `e_out` as decimal texts in lowest terms, and the
  two points of a window or an edge).  Each piece says what it starts from:
  nothing (a seed), the wall vertices handed to the ladder, the fan piece
  before it or the graph piece before it.  A cell that was not proved leaves
  no piece, and the first half of a graph span whose second half fails is
  dropped again.
- `spong_fence_plan_box` and the box of a fan piece.  A box is an
  axis-aligned rectangle with one coordinate lateral and the other the travel
  coordinate.  It is proved when the travel component of \(F\) keeps one
  strict sign on it (two univariate tests, because \(F_a = 2(B - aA)\) is
  affine in \(a\) and \(F_b = a(2B' - aA')\) is \(a\) times an affine
  function), the loss is above the top level on the travel edge the flow
  enters by and below the bottom level on the other, and the Bezier points of
  the arcs are strictly inside.  Then every level between the two is a graph
  over the lateral coordinate right across the box and the box holds no
  critical point.  When a fan cell is accepted the ladder looks for such a
  box (margins of 1/16, 1/4, 1, 4 of the travel extent, first that passes)
  and records it in the piece with the way it ties the piece to the fan piece
  before: in the same chart with a box that also holds the last arc of each
  wall of that piece; across a change of chart, when in addition the lateral
  component keeps the right sign on the box before and the boxes overlap; or
  not at all, a box for the piece alone.  The box is recorded, not required:
  a fan cell without one is accepted as before, and `record()` is unchanged.
- `spong_fence_plan_free`: no critical point over an interval of \(b\).  The
  critical points of the loss are the points \(a = B/A\) at the real roots
  of \(B\,N\), \(N = A'B - 2B'A\), so a piece whose \(b\)-values lie in
  an interval on which \(B\,N\) keeps one sign holds none.  Every piece
  reports such an interval (`free_b`: the hull of its \(b\)-values, a little
  widened) and whether the sign test passed on it (`free`).  This is what
  turns "an orbit in these cells stays in them until it has passed the last
  exit rung" into "it passes the last exit rung": a gradient flow cannot stay
  in a compact set that holds no critical point
  (`isabelle/Graph_Cell.thy`, `gchain_reach`).  Recorded, not required, and
  not counted in `tests`.

- **Straight rungs.**  `spong_fence_plan_straight` reads a fan piece as a run
  by itself in one of the two axis charts: one coordinate is lateral, the
  other the travel coordinate.  The piece is proved in the chart when,
  exactly, the travel coordinate is strictly monotone along every arc of both
  walls, in one direction; the two walls start at different travel
  coordinates and end at different ones; with the straight segment between
  the two first wall vertices put in front of the wall that starts later and
  the segment between the two last behind the wall that ends first, every
  band (a stretch between the travel coordinates at which arcs end) has the
  travel component of \(F\) of that one sign on its own box, the hull of the
  B\'ezier points of its two arcs widened by an eighth of each side plus 1/64
  of the larger; the entry segment is crossed in the sense of the wall it
  stands for; and the arcs opposite the entry segment lie on their own side of
  its line.  These are the tests of `sthrough` in `isabelle/Straight.thy` for
  the run that `srun_of` in `isabelle/Certificate.thy` makes of the piece, so
  a piece proved here is one the checker accepts; the theorem is that an
  orbit on the segment between the piece's first wall vertices is later on
  the segment between its last.  Pieces in a row share those segments, so they
  need nothing more to be joined, whatever their charts, and the loss does
  not appear: no level, no box of the piece.  Every fan piece records the
  chart it was proved in (`straight_lateral`, `straight_sign`; the chart of
  the fan piece before is tried first, then the chart of its box, then the
  other), or none.  Recorded, not required; the tests are counted apart
  (`straight_tests`).

The pieces are the ladder's certificate: with the model's \(A\) and \(B\) they
are enough to form every tested curve again and repeat every exact test, and
they carry nothing of how the proposal was found.  They state no more than
was tested.  A fan piece says that its two walls are crossed inward and
descend.  Its rungs are level curves of the loss, which are no tested
objects: that a level curve joins the two walls with no critical point
between them is shown only where the piece has a box.  A stretch of fan
pieces tied by their boxes is what `isabelle/Certificate.thy` checks:
`scripts/ladder_certificate.py` writes the pieces of a stretch as a file of
integers, and the checker, compiled once inside Isabelle/HOL, turns an
accepted file into the theorem that an orbit entering the stretch between its
walls stays between them down to its last level.  The reading with straight
rungs needs no box and no tie: `scripts/ladder_certificate.py::straight_parts`
writes every fan piece that has a chart as a run of its own, and fan pieces
followed through a window by graph pieces as one file, in which the checker
tests exactly that the segment between the last wall vertices lies in the
first graph cell (`sgcert_ok`); `scripts/launch_block.py --certificates DIR`
writes those files for every launched branch.  For the backend itself a
window (a fan's ends or the other chart's exit taken into a graph cell, a
graph cell's exit handed to a fan) is still placed in binary64 and is not an
exact join; continuing a graph cell in its chart and entering one through an
edge are.

The arithmetic of a proposal is part of its definition: IEEE `+ - * /` and
`sqrt`, each rounded once, no fused multiply-add, lengths as
`sqrt(x*x + y*y)`, no libm, the coefficient sums by Horner in that arithmetic.
The file carries the three contraction-off mechanisms of `spong_potential.c`.
Given the same values from the field's kernels and the stepper, a proposal is
then the same on every platform, and so is the record of a ladder, since
everything after the proposal is exact.

A vertex, a loss or a level that is not finite never passes for "nothing left
to prove": a wall that cannot be read cannot be carried, a ladder vertex where
the field vanishes gets no seed, and a graph cell on such data is a failed
cell.  (An unordered comparison let such a wall through the Python script as a
cell with no arcs and no tests.)

The Python binding is `FencePlan.fan_cell`, `FencePlan.graph_cell` and
`FencePlan.ladder`, which returns a `spong._native.Ladder` (`advance`, `done`,
`record`, `pieces`); a fan piece carries its box as `box` (`None` without one)
and the chart it is proved in with straight rungs as `straight` (`{"lateral",
"sign"}`, or `None`), and every piece its interval of \(b\) as `free` (`None`
where the sign test did not pass).

Qualification: `tests/c/test_spong_ladder.c` (C ABI) and
`tests/test_native_ladder.py`, which keeps the Python implementation these
functions replaced, in the same arithmetic and with `fractions.Fraction` for
the graph chart, and requires identical cells and identical records: every
binary64 value bit for bit, the carried half-width as the same rational.  The
same file repeats every exact test behind the pieces of a ladder in
`fractions.Fraction`, with its own polynomial arithmetic and Bernstein sign
and no call into the backend, and checks the joins that are exact; the boxes
and their ties, and the pieces proved with straight rungs, are repeated the
same way.  The
users are `scripts/fan_ladder.py` and `scripts/launch_block.py`, which
marshal a trace, watch the clock and report; they certify nothing.  The join
where the chart changes inside a run is placed in binary64 and not tested,
and the start of a launched ladder (which exit edge, which trace vertex) is
still chosen in `scripts/launch_block.py`.
