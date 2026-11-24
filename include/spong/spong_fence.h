#ifndef SPONG_FENCE_H
#define SPONG_FENCE_H

/*
 * Exact fence tests for the descent field of L = C - 2 a B(b) + a^2 A(b),
 *
 *     Fa = 2 B(b) - 2 a A(b),        Fb = 2 a B'(b) - a^2 A'(b).
 *
 * A fence piece is a polynomial arc p(s) = (pa(s), pb(s)), 0 <= s <= 1, with
 * rational coefficients.  An orbit cannot leave a region through a piece of
 * its boundary that the field crosses inward, and "crosses inward along the
 * whole piece" is the statement that one univariate polynomial has one strict
 * sign on [0, 1].  This module decides such signs and nothing else.
 *
 * The decision is exact.  Denominators are cleared once, the field is
 * composed with the arc in integer arithmetic, and the sign is read from the
 * Bernstein coefficients on [0, 1]: all positive or all negative decides; a
 * zero or a sign change between the two end values decides (no strict sign);
 * otherwise the interval is halved by de Casteljau's rule and both halves are
 * examined, to a depth the caller sets.  A piece still undecided at that
 * depth is reported unresolved, never guessed.
 *
 * Floating point proposes the arcs; this module disposes of them.  It takes
 * no tolerance and returns no magnitude.
 */

#include <stddef.h>
#include <stdint.h>

#include "spong_exact.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct spong_fence_plan spong_fence_plan;

typedef struct {
    uint32_t max_depth;              /* halvings allowed along one branch */
    uint64_t max_coefficient_bits;   /* zero means unlimited */
} spong_fence_policy;

typedef struct {
    int32_t status;      /* spong_exact_status */
    int32_t sign;        /* +1 or -1: that strict sign on all of [0, 1];
                            0: the polynomial vanishes or changes sign there */
    uint32_t resolved;   /* zero when max_depth was reached undecided */
    uint32_t degree;     /* of the tested polynomial (0 for the zero polynomial) */
    uint32_t pieces;     /* Bernstein pieces examined */
    uint64_t peak_coefficient_bits;
} spong_fence_sign;

typedef enum {
    SPONG_FENCE_CROSS = 0,   /* p' x F = pa' Fb - pb' Fa */
    SPONG_FENCE_DOT = 1,     /* p' . F = pa' Fa + pb' Fb */
    SPONG_FENCE_LINEAR = 2,  /* w . F = w0 Fa + w1 Fb */
    SPONG_FENCE_CONE = 3     /* (w . F)^2 - k (u . F)^2, u = (-w1, w0) */
} spong_fence_form;

/*
 * One test along an arc.  w0, w1 are read by LINEAR and CONE, k by CONE;
 * each is a canonical decimal numerator with a positive decimal denominator
 * (a NULL denominator means 1).
 */
typedef struct {
    int32_t form;        /* spong_fence_form */
    const char *w0_numerator;
    const char *w0_denominator;
    const char *w1_numerator;
    const char *w1_denominator;
    const char *k_numerator;
    const char *k_denominator;
} spong_fence_query;

/*
 * Sign on [0, 1] of an ascending-order rational polynomial.  denominators
 * may be NULL (all 1); otherwise every entry is a positive decimal integer.
 * Returns a spong_exact_status, also stored in out->status.
 */
SPONG_API int spong_polynomial_sign_unit_decimal(
    const char *const *numerators,
    const char *const *denominators,
    size_t count,
    const spong_fence_policy *policy,
    spong_fence_sign *out);

/*
 * The model: A(b) = sum a_k b^k / a_denominator and likewise B, ascending
 * integer numerators over one positive denominator each.  Returns a
 * spong_exact_status; on SPONG_EXACT_OK the caller owns *plan.
 */
SPONG_API int spong_fence_plan_create_decimal(
    const char *const *a_numerators, size_t a_count,
    const char *a_denominator,
    const char *const *b_numerators, size_t b_count,
    const char *b_denominator,
    spong_fence_plan **plan);

SPONG_API void spong_fence_plan_destroy(spong_fence_plan *plan);

/*
 * Signs along the arc with ascending rational coefficients pa, pb (counts at
 * least 1; denominators may be NULL).  out receives query_count results.
 * The plan is not modified, so one plan serves concurrent callers.  Returns
 * SPONG_EXACT_OK when every query was evaluated (resolved or not), else the
 * first failing status.
 */
SPONG_API int spong_fence_plan_arc_signs_decimal(
    const spong_fence_plan *plan,
    const char *const *pa_numerators, const char *const *pa_denominators,
    size_t pa_count,
    const char *const *pb_numerators, const char *const *pb_denominators,
    size_t pb_count,
    const spong_fence_query *queries, size_t query_count,
    const spong_fence_policy *policy,
    spong_fence_sign *out);

/*
 * The cubic arc through p0 and p1 with end derivatives m0 and m1,
 *
 *     p(s) = p0 + m0 s + (3 (p1 - p0) - 2 m0 - m1) s^2
 *               + (2 (p0 - p1) + m0 + m1) s^3,
 *
 * the eight binary64 values taken exactly.  This is the wall arc of an
 * integration fan; cross and dot receive the CROSS and DOT signs.
 */
SPONG_API int spong_fence_plan_hermite_signs(
    const spong_fence_plan *plan,
    const double p0[2], const double m0[2],
    const double p1[2], const double m1[2],
    const spong_fence_policy *policy,
    spong_fence_sign *cross,
    spong_fence_sign *dot);

/*
 * A launch block at a saddle (isabelle/Launch.thy, theorem launch_block).
 *
 * K is the quadrilateral through four binary64 corners, taken exactly, with
 * edges in order: exit+ (corner 0 to 1), a side (1 to 2), exit- (2 to 3), a
 * side (3 to 0).  With s the given vector, u = (-s[1], s[0]) its quarter
 * turn, x = s . F, y = u . F and Q = x^2 - kappa^2 y^2, the conditions are
 *
 *   convex  K is strictly convex;
 *   (C1)    the saddle lies strictly inside K: it is the point
 *           (B(b)/A(b), b) for one b in [b_lo, b_hi], and the box that
 *           encloses it is tested against the four edges;
 *   (C3)    Q > 0 along both sides, y > 0 along exit+, y < 0 along exit-;
 *   (C4)    the field crosses each exit edge strictly outward;
 *   (C2)    2 g_ss x^2 + 2 (1 - kappa^2) g_su x y - 2 kappa^2 g_uu y^2
 *           >= c (x^2 + y^2) for all x, y at every point of K, g being the
 *           Hessian of L in the basis (s, u).  K is the image of the unit
 *           square under the bilinear map through its corners; a rectangle
 *           of the square is decided by interval arithmetic on the bounding
 *           box of its four corner images, with Bernstein ranges for the
 *           polynomials in b, and halved across its longer image side until
 *           it is decided or max_pieces is spent.
 *
 * They are evaluated in that order and evaluation stops at the first one
 * that is not shown; the entries after it stay zero.  A zero therefore means
 * "not shown", never "false".
 */
typedef struct {
    double corner[4][2];     /* (a, b) of the four corners */
    double s[2];
    double kappa;
    double c;
} spong_launch_block;

typedef struct {
    uint32_t max_depth;              /* halvings in the edge tests */
    uint32_t max_pieces;             /* pieces of K for (C2) */
    uint64_t max_coefficient_bits;   /* edge tests; zero means unlimited */
} spong_launch_policy;

typedef struct {
    int32_t status;          /* spong_exact_status */
    int32_t orientation;     /* +1 or -1 for a strictly convex K, else 0 */
    int32_t saddle_inside;   /* (C1) */
    int32_t side[2];         /* (C3) on the sides 1-2 and 3-0 */
    int32_t exit[2];         /* (C3) and (C4) on exit+ and exit- */
    int32_t cone;            /* (C2) */
    uint32_t pieces;         /* pieces of K examined for (C2) */
    double speed2_bound;     /* with cone: an upper bound of |F|^2 on K */
} spong_launch_verdict;

SPONG_API int spong_fence_plan_launch_block(
    const spong_fence_plan *plan,
    const spong_launch_block *block,
    const char *b_lo_numerator, const char *b_lo_denominator,
    const char *b_hi_numerator, const char *b_hi_denominator,
    const spong_launch_policy *policy,
    spong_launch_verdict *out);

/* ------------------------------------------------------------------ */
/* a cell of the graph chart                                            */
/* ------------------------------------------------------------------ */

/*
 * A window in a graph chart.  In chart 0 the abscissa is x = a and y = b;
 * in chart 1, x = b and y = a.  Over an interval of x the cell is
 * |y - h(x)| <= e(x), h a cubic and e linear, both rational.  Its boundary
 * is the two fences y = h(x) +- e(x) and the two rungs at the ends of the
 * interval; when p' x F has the right strict sign along all four the flow
 * enters through the first rung and leaves only through the last.
 *
 * The half-width at the last rung is carried exactly into the next cell of
 * the same chart.  spong_fence_width holds it: a positive rational, or
 * nothing yet.
 */
typedef struct spong_fence_width spong_fence_width;

SPONG_API int spong_fence_width_create(spong_fence_width **width);
SPONG_API void spong_fence_width_destroy(spong_fence_width *width);

/* A positive rational; a NULL denominator means 1. */
SPONG_API int spong_fence_width_set_decimal(
    spong_fence_width *width, const char *numerator, const char *denominator);

/*
 * The half-width in lowest terms, 0 over 1 when none is held.  The caller
 * releases both texts with spong_fence_text_free.
 */
SPONG_API int spong_fence_width_decimal(
    const spong_fence_width *width, char **numerator, char **denominator);
SPONG_API void spong_fence_text_free(char *text);

typedef enum {
    SPONG_GRAPH_CONTINUE = 0,   /* enter with the half-width held in *width */
    SPONG_GRAPH_WINDOW = 1,     /* two points to be taken inside the entry */
    SPONG_GRAPH_EDGE = 2,       /* a straight segment that must lie in the cell */
    SPONG_GRAPH_FRESH = 3       /* nothing to continue: widths from a length */
} spong_graph_entry;

typedef struct {
    int32_t chart;            /* 0: x = a, y = b;  1: x = b, y = a */
    int32_t entry;            /* spong_graph_entry */
    double v0[2], v1[2];      /* (a, b) of the first and of the last vertex */
    uint32_t slope_count;     /* proposals for dy/dx at the vertices: 0, 1, 2 */
    double slope[2][2];       /* [proposal] at v0, at v1 */
    double point[2][2];       /* WINDOW, EDGE: (a, b) of the two points */
    double scale;             /* FRESH: a length */
} spong_graph_request;

typedef struct {
    int32_t status;           /* spong_exact_status */
    int32_t proved;           /* all tests of one candidate passed */
    double upper[2];          /* proved: (a, b) of the exit points, y at the */
    double lower[2];          /*   last vertex +- the exit half-width, nearest */
    double entry_gap;         /* proved: twice the entry half-width, nearest */
    double exit_gap;          /* proved: twice the exit half-width, nearest */
    int32_t extended;         /* proved: the cell starts off its first vertex */
    uint32_t tests;           /* exact tests asked for */
    int32_t free;             /* proved: B N keeps one sign on [free_lo, free_hi] */
    double free_lo, free_hi;  /* proved: an interval of b that holds the cell */
} spong_graph_cell;

/*
 * What defines a proved graph cell exactly: the slopes of h at its two
 * vertices and the rationals t_in, e_in and e_out.  With the request's
 * chart and vertices (and, for an EDGE entry, its two points) that is all
 * a checker needs to form the two fences and the two rungs again; nothing
 * of how the candidates were tried is in it.
 */
typedef struct spong_graph_record spong_graph_record;

SPONG_API int spong_graph_record_create(spong_graph_record **record);
SPONG_API void spong_graph_record_destroy(spong_graph_record *record);

typedef enum {
    SPONG_GRAPH_T_IN = 0,
    SPONG_GRAPH_E_IN = 1,
    SPONG_GRAPH_E_OUT = 2
} spong_graph_rational;

/*
 * The slopes dy/dx at the first and at the last vertex.
 * SPONG_EXACT_INVALID_ARGUMENT while no proved cell is held.
 */
SPONG_API int spong_graph_record_slopes(
    const spong_graph_record *record, double slope[2]);

/*
 * One of the three rationals (which: a spong_graph_rational) in lowest
 * terms.  The caller releases both texts with spong_fence_text_free.
 * SPONG_EXACT_INVALID_ARGUMENT while no proved cell is held.
 */
SPONG_API int spong_graph_record_decimal(
    const spong_graph_record *record, int32_t which,
    char **numerator, char **denominator);

/*
 * One graph cell from v0 to v1, all of it in rational arithmetic on the
 * binary64 data taken exactly.
 *
 * For each slope proposal in turn, h is the cubic Hermite interpolant of y
 * through the two vertices with those slopes, in t = (x - x0)/(x1 - x0).
 * The cell runs over t in [t_in, 1] and e is linear in t from e_in to e_out.
 *
 *   CONTINUE  t_in = 0 and e_in is the half-width held in *width.
 *   WINDOW    t_in = min(0, t of the points), moved back by an eighth when
 *             negative; e_in is 9/8, 2, 8, 32 times the largest |y - h| of
 *             the two points.  Skipped when t_in < -1/2.
 *   EDGE      t_in is the smaller t of the two points (no earlier: behind
 *             the edge is the launch block and its saddle); e_in as for
 *             WINDOW; in addition |y - h(x)| < e(x) must hold along the
 *             whole segment.  Skipped unless -1/2 <= t_in and both t < 1.
 *   FRESH     t_in = 0; e_in is 3/10, 3/100, 3/1000, 3e-5, 3e-8, 3e-11
 *             times scale.
 *
 * No half-width is below 64 units in the last place of the larger |y| of
 * the two vertices.  For each e_in in the order given, e_out is e_in times
 * 1, 1/4, 1/16, 4, 16, 64 in that order, and the first candidate for which
 * p' x F has the strict sign of a fence on both fences, and of a rung
 * crossed forward on both rungs, is returned; *width then holds e_out and
 * *record, when record is not NULL, the cell.  Otherwise proved is 0 and
 * *width and *record are unchanged.
 *
 * Returns a spong_exact_status, also stored in out->status;
 * SPONG_EXACT_INVALID_ARGUMENT when a value read is not finite or CONTINUE
 * is asked for with nothing held.
 */
SPONG_API int spong_fence_plan_graph_cell(
    const spong_fence_plan *plan,
    const spong_graph_request *request,
    spong_fence_width *width,
    const spong_fence_policy *policy,
    spong_graph_record *record,
    spong_graph_cell *out);

/*
 * A box for the walls of a fan piece (isabelle/Checker.thy: travel_ok,
 * edges_ok, arc_in).  In the chart "lateral" one coordinate is lateral and
 * the other is the travel coordinate.  The box is proved when, exactly,
 *
 *   the travel component of F keeps one strict sign on the box
 *   (F_a = 2 (B - a A) is affine in a and F_b = a (2 B' - a A') is a times
 *   an affine function, so the sign at both ends of the a-interval for all b
 *   of the box is enough; for F_b zero must be outside the a-interval),
 *
 *   the loss is above c0 on the travel edge the flow enters by and below c1
 *   on the other, c0 being the higher (top_highest) or the lower of the
 *   levels of the two top points and c1 the higher of the levels of the two
 *   bottom points, with c1 < c0,
 *
 *   and the Bezier points of every arc are strictly inside the box.
 *
 * All binary64 input is taken exactly.  Levels are a^2 A(b) - 2 a B(b).
 */
typedef struct {
    int32_t lateral;       /* 0: lateral a, travel b;  1: lateral b, travel a */
    int32_t top_highest;   /* serve from the higher of the two top levels */
    double lo[2], hi[2];   /* a in [lo[0], hi[0]], b in [lo[1], hi[1]] */
    double top[2][2];      /* (a, b) of the two top points */
    double bottom[2][2];   /* (a, b) of the two bottom points */
} spong_box_request;

typedef struct {
    int32_t status;        /* spong_exact_status */
    int32_t proved;        /* every condition holds */
    int32_t sign;          /* of the travel component on the box; 0: none */
    int32_t lateral_sign;  /* of the lateral component on the box; 0: none */
    int32_t top_order;     /* sign of level(top[0]) - level(top[1]) */
    uint32_t tests;        /* polynomial sign tests made */
} spong_box_result;

/*
 * No critical point over an interval of b.  The critical points of the loss
 * are the points a = B/A at the real roots of B N, N = A'B - 2 B'A.  *sign
 * receives the strict sign of B N on [lo, hi], or 0 if it has none there (or
 * was not decided at max_depth).  A cell whose b-values lie in an interval
 * with a sign holds no critical point (isabelle/Graph_Cell.thy, gfree).
 * A proved graph cell reports such an interval and the answer for it; the
 * test is not counted in its "tests".
 */
SPONG_API int spong_fence_plan_free(
    const spong_fence_plan *plan,
    double lo, double hi,
    const spong_fence_policy *policy,
    int32_t *sign);

/* arcs: count Hermite arcs, eight doubles each (p0, m0, p1, m1). */
SPONG_API int spong_fence_plan_box(
    const spong_fence_plan *plan,
    const spong_box_request *request,
    const double *arcs, size_t count,
    const spong_fence_policy *policy,
    spong_box_result *out);

/*
 * A fan piece read with straight rungs, as a run by itself in the chart
 * "lateral" (isabelle/Straight.thy: sthrough; isabelle/Certificate.thy:
 * srun_of, smk).  The piece is proved when, exactly,
 *
 *   the travel coordinate is strictly monotone along every arc, in one
 *   direction for all of them (the result's sign);
 *
 *   the two walls start at different travel coordinates and end at different
 *   ones.  The segment between the two first vertices is put in front of the
 *   wall that starts later and the segment between the two last behind the
 *   wall that ends first; the bands are the stretches between the travel
 *   coordinates at which arcs end, each with the box that is the hull of the
 *   Bezier points of its two arcs, every side wider by an eighth of itself
 *   plus 1/64 of the larger side;
 *
 *   on the box of every band the travel component of F has that sign (as in
 *   spong_fence_plan_box);
 *
 *   the entry segment is crossed in the sense of the wall it stands for
 *   (p' x F > 0 for the right wall, < 0 for the left);
 *
 *   and in every band that has the entry segment, the other arc lies on its
 *   own side of the line through the segment, weakly: the polynomial
 *   dt (lat - lat0) - dl (trv - trv0) along it has one strict sign on [0, 1],
 *   or vanishes at 0 and has that sign after division by s.
 *
 * The crossing of the wall arcs themselves is not tested here: a proved fan
 * cell has it.  All binary64 input is taken exactly.
 */
typedef struct {
    int32_t status;        /* spong_exact_status */
    int32_t proved;        /* every condition holds */
    int32_t sign;          /* direction of travel along the arcs; 0: none */
    uint32_t bands;        /* bands examined */
    uint32_t tests;        /* polynomial sign tests made */
} spong_straight_result;

/* right, left: Hermite arcs of the two walls, eight doubles each. */
SPONG_API int spong_fence_plan_straight(
    const spong_fence_plan *plan,
    int32_t lateral,       /* 0: lateral a, travel b;  1: lateral b, travel a */
    const double *right, size_t right_count,
    const double *left, size_t left_count,
    const spong_fence_policy *policy,
    spong_straight_result *out);

#ifdef __cplusplus
}
#endif

#endif
