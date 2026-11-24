#include "spong/spong_ladder.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

/*
 * The proposal's arithmetic is part of its definition (see the header): one
 * fused multiply-add changes a node in its last place, the node is the data
 * of an exact test, and the record of a ladder is compared bit for bit with
 * the reference.  Three mechanisms keep contraction off, because no one of
 * them is honoured by every compiler: the ISO pragma, gcc's file-scope
 * optimize pragma, and the block-scope clang pragma at the top of every
 * function that computes (as in spong_potential.c).
 */
#if defined(__clang__)
#  pragma STDC FP_CONTRACT OFF
#  define SPONG_FP_EXACT   _Pragma("clang fp contract(off)")
#elif defined(__GNUC__)
#  pragma GCC optimize ("fp-contract=off")   /* gcc ignores the ISO pragma */
#  define SPONG_FP_EXACT
#else
#  define SPONG_FP_EXACT
#endif

static const double FAN_EPS[7] = {1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2};
static const size_t FAN_TIER[3] = {0, 3, 7};     /* small angles, then large */
static const uint32_t FAN_SUBSTEPS[3] = {2, 8, 32};

void spong_fan_policy_default(spong_fan_policy *policy) {
    if (policy == NULL)
        return;
    policy->order = 6;
    policy->max_depth = 10;
    policy->turn_depth = 7;
    policy->max_nodes = 160;
    policy->tan_turn = 0.10033467208545055;      /* tan(0.1) */
    policy->speed = 1.25;
}

typedef struct {
    const spong_field *field;
    const spong_fence_plan *plan;
    spong_fan_policy policy;
    spong_fence_policy test;
} fan_ctx;

static double norm2(double x, double y) {
    SPONG_FP_EXACT
    return sqrt(x * x + y * y);
}

static void descent(const spong_field *field, const double q[2], double f[2]) {
    double g[2];
    spong_field_gradient(field, q[0], q[1], g);
    f[0] = -g[0];
    f[1] = -g[1];
}

/* Unit normal to the field on the given side (+1 right, clockwise; -1 left). */
static void outward(const double f[2], int side, double n[2]) {
    SPONG_FP_EXACT
    double r = norm2(f[0], f[1]);
    n[0] = f[1] / r;
    n[1] = (-f[0]) / r;
    if (side < 0) {
        n[0] = -n[0];
        n[1] = -n[1];
    }
}

static int finite2(const double q[2]) {
    return isfinite(q[0]) && isfinite(q[1]);
}

/*
 * Append to pts (pairs, *count of them so far) the nodes from q down to the
 * loss level target: one step of the stepper, or two halves of it where the
 * field turns too much or the speed changes too much across the step.  May
 * append nothing (the level is not below q in binary64) or a node that is
 * not finite (the stepper failed); the caller looks.
 */
static void advance(const fan_ctx *c, const double q[2], double target,
                    uint32_t depth, double *pts, size_t *count) {
    SPONG_FP_EXACT
    double dloss = target - spong_field_loss(c->field, q[0], q[1]);
    if (!(dloss < 0.0))
        return;
    double qn[2];
    if (!spong_potential_step(c->field, q, dloss, c->policy.order, qn)) {
        qn[0] = NAN;
        qn[1] = NAN;
    }
    if (depth > 0 && finite2(qn)) {
        double f0[2], f1[2];
        descent(c->field, q, f0);
        descent(c->field, qn, f1);
        double cross = f0[0] * f1[1] - f0[1] * f1[0];
        double dot = f0[0] * f1[0] + f0[1] * f1[1];
        int turned = !(dot > 0.0 && fabs(cross) <= c->policy.tan_turn * dot);
        double n0 = f0[0] * f0[0] + f0[1] * f0[1];
        double n1 = f1[0] * f1[0] + f1[1] * f1[1];
        if (turned || !(n0 <= c->policy.speed * n1) ||
            !(n1 <= c->policy.speed * n0)) {
            size_t mark = *count;
            advance(c, q, spong_field_loss(c->field, q[0], q[1]) + 0.5 * dloss,
                    depth - 1, pts, count);
            if (*count > mark && finite2(pts + 2 * (*count - 1))) {
                double last[2];
                last[0] = pts[2 * (*count - 1)];
                last[1] = pts[2 * (*count - 1) + 1];
                advance(c, last, target, depth - 1, pts, count);
                return;
            }
            *count = mark;         /* the halves failed: keep the whole step */
        }
    }
    pts[2 * *count] = qn[0];
    pts[2 * *count + 1] = qn[1];
    ++*count;
}

/*
 * The neighbour from q down to the level in nsub substeps.  Returns 1 with
 * its nodes (q alone when q is already at or below the level), 0 when the
 * stepper cannot do it or the wall would have too many nodes.  A vertex, a
 * loss or a level that is not finite is a wall that cannot be carried: an
 * unordered comparison must never pass for "already below the level".
 */
static int carry(const fan_ctx *c, const double q0[2], double level,
                 uint32_t nsub, double *pts, size_t *count) {
    SPONG_FP_EXACT
    double q[2];
    q[0] = pts[0] = q0[0];
    q[1] = pts[1] = q0[1];
    *count = 1;
    double start = spong_field_loss(c->field, q[0], q[1]);
    if (!finite2(q) || !isfinite(start) || !isfinite(level))
        return 0;
    if (!(start > level))
        return 1;
    for (uint32_t j = 0; j < nsub; ++j) {
        double loss = spong_field_loss(c->field, q[0], q[1]);
        double dloss = (level - loss) / (double)(nsub - j);
        if (!(dloss < 0.0))
            break;
        size_t mark = *count;
        advance(c, q, loss + dloss, c->policy.turn_depth, pts, count);
        if (*count == mark)
            return 0;
        for (size_t i = mark; i < *count; ++i)
            if (!finite2(pts + 2 * i))
                return 0;
        if (*count > (size_t)c->policy.max_nodes)
            return 0;
        q[0] = pts[2 * (*count - 1)];
        q[1] = pts[2 * (*count - 1) + 1];
    }
    return 1;
}

/*
 * The wall through the carried nodes pts, opened outward by eps: its nodes
 * go to nodes, its arcs (p0, m0, p1, m1) to arcs.  Returns the number of
 * arcs, or -1 when two consecutive nodes coincide.
 */
static long wall_arcs(const fan_ctx *c, const double *pts, size_t count,
                      int side, double eps, double *nodes, double *tangents,
                      double *arcs) {
    SPONG_FP_EXACT
    double length = 0.0, f[2], n[2];
    nodes[0] = pts[0];
    nodes[1] = pts[1];
    for (size_t j = 1; j < count; ++j) {
        length += norm2(pts[2 * j] - pts[2 * j - 2], pts[2 * j + 1] - pts[2 * j - 1]);
        descent(c->field, pts + 2 * j, f);
        outward(f, side, n);
        double push = eps * length;
        nodes[2 * j] = pts[2 * j] + push * n[0];
        nodes[2 * j + 1] = pts[2 * j + 1] + push * n[1];
    }
    for (size_t j = 0; j < count; ++j) {
        descent(c->field, nodes + 2 * j, f);
        outward(f, side, n);
        double r = norm2(f[0], f[1]);
        tangents[2 * j] = f[0] / r + eps * n[0];
        tangents[2 * j + 1] = f[1] / r + eps * n[1];
    }
    for (size_t j = 0; j + 1 < count; ++j) {
        double chord = norm2(nodes[2 * j + 2] - nodes[2 * j],
                             nodes[2 * j + 3] - nodes[2 * j + 1]);
        if (chord == 0.0)
            return -1;
        double *a = arcs + 8 * j;
        a[0] = nodes[2 * j];
        a[1] = nodes[2 * j + 1];
        a[2] = chord * tangents[2 * j];
        a[3] = chord * tangents[2 * j + 1];
        a[4] = nodes[2 * j + 2];
        a[5] = nodes[2 * j + 3];
        a[6] = chord * tangents[2 * j + 2];
        a[7] = chord * tangents[2 * j + 3];
    }
    return (long)count - 1;
}

int spong_fan_cell_propose(
        const spong_field *field, const spong_fence_plan *plan,
        const double right[2], const double left[2], double level,
        const spong_fan_policy *policy, double *arc_data, size_t arc_capacity,
        spong_fan_cell *out) {
    SPONG_FP_EXACT
    if (out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    memset(out, 0, sizeof(*out));
    out->status = SPONG_EXACT_INVALID_ARGUMENT;
    out->outcome = SPONG_FAN_NO_CARRY;
    if (field == NULL || plan == NULL || right == NULL || left == NULL)
        return out->status;
    fan_ctx c;
    c.field = field;
    c.plan = plan;
    if (policy != NULL)
        c.policy = *policy;
    else
        spong_fan_policy_default(&c.policy);
    if ((c.policy.order != 4 && c.policy.order != 6 && c.policy.order != 8) ||
        c.policy.turn_depth > 16 || c.policy.max_nodes == 0)
        return out->status;
    c.test.max_depth = c.policy.max_depth;
    c.test.max_coefficient_bits = 0;

    /* a carry never holds more than this many nodes: the limit, plus one
       substep's worth appended before the limit is looked at */
    size_t cap = (size_t)c.policy.max_nodes + ((size_t)1 << c.policy.turn_depth) + 2;
    /* 3 refinements x 2 walls of carried nodes; nodes, tangents and arcs of
       the wall under test, per side */
    double *block = (double *)malloc((6 * 2 * cap + 2 * (2 + 2 + 8) * cap) * sizeof(double));
    if (block == NULL) {
        out->status = SPONG_EXACT_ALLOCATION_FAILURE;
        return out->status;
    }
    double *paths = block;                         /* [refinement][side] */
    double *nodes = block + 12 * cap;              /* [side] */
    double *tangents = nodes + 4 * cap;
    double *arcs = tangents + 4 * cap;             /* [side], 8 per arc */
    size_t counts[3][2];
    int state[3] = {0, 0, 0};                      /* 0 not made, 1 made, -1 failed */
    const double *start[2];
    start[0] = right;
    start[1] = left;
    const int sides[2] = {1, -1};
    int status = SPONG_EXACT_OK;
    int proved = 0;

    for (int tier = 0; tier < 2 && !proved && status == SPONG_EXACT_OK; ++tier) {
        for (int r = 0; r < 3 && !proved && status == SPONG_EXACT_OK; ++r) {
            if (state[r] == 0) {
                int ok = 1;
                for (int s = 0; s < 2; ++s)
                    if (!carry(&c, start[s], level, FAN_SUBSTEPS[r],
                               paths + (2 * (size_t)r + (size_t)s) * 2 * cap,
                               &counts[r][s]))
                        ok = 0;
                state[r] = ok ? 1 : -1;
            }
            if (state[r] < 0)
                continue;
            for (size_t e = FAN_TIER[tier];
                 e < FAN_TIER[tier + 1] && !proved && status == SPONG_EXACT_OK; ++e) {
                double eps = FAN_EPS[e], grown = 0.0;
                long made[2] = {0, 0};
                int ok = 1;
                for (int s = 0; s < 2 && ok; ++s) {
                    const double *pts = paths + (2 * (size_t)r + (size_t)s) * 2 * cap;
                    size_t count = counts[r][s];
                    double *wn = nodes + (size_t)s * 2 * cap;
                    double *wa = arcs + (size_t)s * 8 * cap;
                    made[s] = wall_arcs(&c, pts, count, sides[s], eps, wn,
                                        tangents + (size_t)s * 2 * cap, wa);
                    if (made[s] < 0) {
                        ok = 0;
                        break;
                    }
                    for (long j = 0; j < made[s]; ++j) {
                        spong_fence_sign cross, dot;
                        out->tests += 2;
                        int t = spong_fence_plan_hermite_signs(
                            plan, wa + 8 * j, wa + 8 * j + 2, wa + 8 * j + 4,
                            wa + 8 * j + 6, &c.test, &cross, &dot);
                        if (t == SPONG_EXACT_INVALID_ARGUMENT) {
                            ok = 0;        /* a node that is not finite */
                            break;
                        }
                        if (t != SPONG_EXACT_OK) {
                            status = t;
                            ok = 0;
                            break;
                        }
                        if (!(cross.resolved && cross.sign == sides[s] &&
                              dot.resolved && dot.sign == 1)) {
                            ok = 0;
                            break;
                        }
                    }
                    if (!ok)
                        break;
                    out->end[s][0] = wn[2 * (count - 1)];
                    out->end[s][1] = wn[2 * (count - 1) + 1];
                    grown += norm2(wn[2 * (count - 1)] - pts[2 * (count - 1)],
                                   wn[2 * (count - 1) + 1] - pts[2 * (count - 1) + 1]);
                }
                if (ok) {
                    proved = 1;
                    out->outcome = SPONG_FAN_PROVED;
                    out->substeps = FAN_SUBSTEPS[r];
                    out->eps = eps;
                    out->grown = grown;
                    out->arcs[0] = (uint32_t)made[0];
                    out->arcs[1] = (uint32_t)made[1];
                    if (arc_data != NULL) {
                        size_t room = arc_capacity / 8, used = 0;
                        for (int s = 0; s < 2; ++s) {
                            size_t take = (size_t)made[s];
                            if (take > room - used)
                                take = room - used;
                            memcpy(arc_data + 8 * used, arcs + (size_t)s * 8 * cap,
                                   8 * take * sizeof(double));
                            used += take;
                        }
                    }
                }
            }
        }
    }
    if (!proved) {
        memset(out->end, 0, sizeof(out->end));
        out->outcome = (state[0] > 0 || state[1] > 0 || state[2] > 0)
                           ? SPONG_FAN_NO_TEST : SPONG_FAN_NO_CARRY;
    }
    free(block);
    out->status = status;
    return status;
}

/* ------------------------------------------------------------------ */
/* the graph chart                                                     */
/* ------------------------------------------------------------------ */

static double horner(const double *c, size_t n, double x) {
    SPONG_FP_EXACT
    double acc = 0.0;
    for (size_t i = n; i-- > 0;)
        acc = acc * x + c[i];
    return acc;
}

/* A, A', A'', B, B', B'' at b, in this module's arithmetic. */
static void base(const spong_field *field, double b, double v[6]) {
    v[0] = horner(field->A, field->nA, b);
    v[1] = horner(field->Ap, field->nAp, b);
    v[2] = horner(field->App, field->nApp, b);
    v[3] = horner(field->B, field->nB, b);
    v[4] = horner(field->Bp, field->nBp, b);
    v[5] = horner(field->Bpp, field->nBpp, b);
}

/*
 * dy/dx of the curve the branch is slaved to: the backbone a = B/A in
 * chart 1, the b-nullcline a = 2B'/A' in chart 0.  Not finite where the
 * curve has no such slope.
 */
static double slaved_slope(const spong_field *field, const double q[2],
                           int chart) {
    SPONG_FP_EXACT
    double v[6];
    base(field, q[1], v);
    if (chart == 1)
        return (v[4] * v[0] - v[3] * v[1]) / (v[0] * v[0]);
    return 1.0 / (2.0 * (v[5] * v[1] - v[4] * v[2]) / (v[1] * v[1]));
}

/*
 * A length for a window at q: the cell length h, cut down to the distance
 * in a to the b-nullclines a = 0 and a = 2B'/A', across which b' changes
 * sign.
 */
static double transverse_scale(const spong_field *field, const double q[2],
                               double h) {
    SPONG_FP_EXACT
    double v[6], cand[3], best = h;
    int have = 0;
    base(field, q[1], v);
    cand[0] = h;
    cand[1] = fabs(q[0]);
    cand[2] = fabs(q[0] - 2.0 * v[4] / v[1]);
    for (int i = 0; i < 3; ++i)
        if (isfinite(cand[i]) && cand[i] > 0.0 && (!have || cand[i] < best)) {
            best = cand[i];
            have = 1;
        }
    return best;
}

int spong_graph_cell_propose(
        const spong_field *field, const spong_fence_plan *plan,
        const double v0[2], const double v1[2], int32_t chart, int32_t entry,
        const double *points, double scale, spong_fence_width *width,
        uint32_t max_depth, spong_graph_record *record, spong_graph_cell *out) {
    SPONG_FP_EXACT
    if (out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    memset(out, 0, sizeof(*out));
    out->status = SPONG_EXACT_INVALID_ARGUMENT;
    if (field == NULL || plan == NULL || v0 == NULL || v1 == NULL ||
        width == NULL || (chart != 0 && chart != 1))
        return out->status;
    const int windowed =
        entry == SPONG_GRAPH_WINDOW || entry == SPONG_GRAPH_EDGE;
    if (windowed && points == NULL)
        return out->status;
    spong_graph_request rq;
    memset(&rq, 0, sizeof(rq));
    rq.chart = chart;
    rq.entry = entry;
    rq.v0[0] = v0[0];
    rq.v0[1] = v0[1];
    rq.v1[0] = v1[0];
    rq.v1[1] = v1[1];
    if (windowed) {
        rq.point[0][0] = points[0];
        rq.point[0][1] = points[1];
        rq.point[1][0] = points[2];
        rq.point[1][1] = points[3];
    }
    rq.scale = scale;
    for (int kind = 0; kind < 2; ++kind) {
        double m[2];
        for (int j = 0; j < 2; ++j) {
            const double *v = j == 0 ? v0 : v1;
            if (kind == 0) {
                double f[2];
                descent(field, v, f);
                double fx = chart == 1 ? f[1] : f[0];
                double fy = chart == 1 ? f[0] : f[1];
                m[j] = fx != 0.0 ? fy / fx : NAN;
            } else {
                m[j] = slaved_slope(field, v, chart);
            }
        }
        if (isfinite(m[0]) && isfinite(m[1])) {
            rq.slope[rq.slope_count][0] = m[0];
            rq.slope[rq.slope_count][1] = m[1];
            ++rq.slope_count;
        }
    }
    spong_fence_policy test;
    test.max_depth = max_depth;
    test.max_coefficient_bits = 0;
    return spong_fence_plan_graph_cell(plan, &rq, width, &test, record, out);
}

/* ------------------------------------------------------------------ */
/* the ladder                                                          */
/* ------------------------------------------------------------------ */

void spong_ladder_options_default(spong_ladder_options *options) {
    if (options == NULL)
        return;
    memset(options, 0, sizeof(*options));
    options->skip = 600;
    options->tail = 40;
    options->max_cells = 200;
    options->gap = 0.3;
    spong_fan_policy_default(&options->fan);
}

enum { ENTRY_STATE = 4, SPAN_DEPTH = 8 };

/* How a graph cell is entered: a spong_graph_entry, or the exit of the
   previous graph cell (continued in its own chart, a window in the other). */
typedef struct {
    int32_t kind;
    int32_t chart;         /* STATE: the chart of the cell that left it */
    double point[4];       /* WINDOW, EDGE: two points; STATE: upper, lower */
    double scale;          /* FRESH */
} graph_entry;

typedef struct {
    int proved;
    int chart;             /* of the last cell */
    spong_graph_cell cell; /* the last cell */
    double entry_gap;      /* of the first cell */
} graph_result;

/* An accepted piece: what spong_ladder_get_piece reports, and what it owns. */
typedef struct {
    spong_ladder_piece info;
    double *arc;           /* fan: the arcs */
    char *text[6];         /* graph: t_in, e_in, e_out, numerator then denominator */
} piece;

struct spong_ladder {
    spong_field field;
    const spong_fence_plan *plan;
    spong_fan_policy fan;
    double gap;
    spong_fence_width *width;      /* exact exit half-width of the graph chart */
    spong_graph_record *record;    /* the graph cell proved last, exactly */
    double *arc_work;              /* arcs of the fan cell proved last */
    size_t arc_room;               /* doubles in arc_work */
    piece *pieces;                 /* accepted, in the order of the flow */
    size_t piece_count, piece_cap;
    double *trace;
    size_t *index;                 /* trace index of each vertex */
    double *level;                 /* loss at each vertex */
    size_t vertices;
    int too_short;
    int32_t status;
    size_t next;                   /* the next cell */
    int have_w;                    /* w holds wall vertices */
    int have_g;                    /* the last cell was a graph cell */
    int linked;                    /* w continues an earlier window */
    int edge;                      /* w is still the launch block's exit edge */
    int first_cell;
    double w[2][2];                /* right, left */
    int g_chart;
    double g_gap, g_upper[2], g_lower[2];
    int run_open, run_has_entry;
    spong_ladder_run run;
    spong_ladder_run *runs;
    size_t run_count;
    spong_ladder_break *breaks;
    size_t break_count;
    uint32_t eps_count[7];
    uint32_t proved, stiff, inside, seen, fan_cells, graph_cells, handoffs;
    uint64_t tests;
    uint64_t box_tests;
    uint32_t boxes, box_same, box_flips;
    uint64_t straight_tests;
    uint32_t straight;
    double arclength;
};

static void piece_release(piece *p) {
    free(p->arc);
    for (int i = 0; i < 6; ++i)
        spong_fence_text_free(p->text[i]);
}

/* Forget the pieces from mark on: the attempt they belonged to failed. */
static void pieces_cut(spong_ladder *L, size_t mark) {
    while (L->piece_count > mark)
        piece_release(&L->pieces[--L->piece_count]);
}

/* Room for one more piece, zeroed; the caller counts it when it is whole. */
static piece *piece_new(spong_ladder *L) {
    if (L->piece_count == L->piece_cap) {
        size_t cap = L->piece_cap ? 2 * L->piece_cap : 64;
        piece *grown = (piece *)realloc(L->pieces, cap * sizeof(piece));
        if (grown == NULL)
            return NULL;
        L->pieces = grown;
        L->piece_cap = cap;
    }
    piece *p = &L->pieces[L->piece_count];
    memset(p, 0, sizeof(*p));
    return p;
}

void spong_ladder_destroy(spong_ladder *L) {
    if (L == NULL)
        return;
    pieces_cut(L, 0);
    free(L->pieces);
    free(L->arc_work);
    spong_graph_record_destroy(L->record);
    spong_fence_width_destroy(L->width);
    free(L->trace);
    free(L->index);
    free(L->level);
    free(L->runs);
    free(L->breaks);
    free(L);
}

int spong_ladder_create(
        const spong_field *field, const spong_fence_plan *plan,
        const double *trace, size_t count,
        const spong_ladder_options *options, spong_ladder **ladder) {
    SPONG_FP_EXACT
    if (ladder == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    *ladder = NULL;
    if (field == NULL || plan == NULL || (trace == NULL && count != 0))
        return SPONG_EXACT_INVALID_ARGUMENT;
    spong_ladder_options opt;
    if (options != NULL)
        opt = *options;
    else
        spong_ladder_options_default(&opt);
    if (opt.max_cells == 0 || !isfinite(opt.gap) ||
        (opt.fan.order != 4 && opt.fan.order != 6 && opt.fan.order != 8) ||
        opt.fan.turn_depth > 16 || opt.fan.max_nodes == 0)
        return SPONG_EXACT_INVALID_ARGUMENT;
    spong_ladder *L = (spong_ladder *)calloc(1, sizeof(*L));
    if (L == NULL)
        return SPONG_EXACT_ALLOCATION_FAILURE;
    L->field = *field;
    L->plan = plan;
    L->fan = opt.fan;
    L->gap = opt.gap;
    L->status = SPONG_EXACT_OK;
    int status = spong_fence_width_create(&L->width);
    if (status == SPONG_EXACT_OK)
        status = spong_graph_record_create(&L->record);
    if (status != SPONG_EXACT_OK) {
        spong_ladder_destroy(L);
        return status;
    }
    /* two walls of a fan cell, each of fewer arcs than a carry has nodes */
    L->arc_room = 16 * ((size_t)opt.fan.max_nodes +
                        ((size_t)1 << opt.fan.turn_depth) + 2);
    L->arc_work = (double *)malloc(L->arc_room * sizeof(double));
    if (L->arc_work == NULL) {
        spong_ladder_destroy(L);
        return SPONG_EXACT_ALLOCATION_FAILURE;
    }
    if (count < (size_t)opt.skip + (size_t)opt.tail + 8) {
        L->too_short = 1;
        *ladder = L;
        return SPONG_EXACT_OK;
    }
    const size_t first = opt.skip, stop = count - opt.tail;
    const size_t n = stop - first;
    const size_t stride = (n + opt.max_cells - 1) / opt.max_cells;
    const size_t picks = (n + stride - 1) / stride;
    L->trace = (double *)malloc(2 * count * sizeof(double));
    L->index = (size_t *)malloc(picks * sizeof(size_t));
    L->level = (double *)malloc(picks * sizeof(double));
    L->runs = (spong_ladder_run *)malloc(picks * sizeof(spong_ladder_run));
    L->breaks = (spong_ladder_break *)malloc(picks * sizeof(spong_ladder_break));
    if (L->trace == NULL || L->index == NULL || L->level == NULL ||
        L->runs == NULL || L->breaks == NULL) {
        spong_ladder_destroy(L);
        return SPONG_EXACT_ALLOCATION_FAILURE;
    }
    memcpy(L->trace, trace, 2 * count * sizeof(double));
    L->index[0] = first;
    L->level[0] = spong_field_loss(&L->field, trace[2 * first], trace[2 * first + 1]);
    L->vertices = 1;
    for (size_t i = first + stride; i < stop; i += stride) {
        double c = spong_field_loss(&L->field, trace[2 * i], trace[2 * i + 1]);
        double last = L->level[L->vertices - 1];
        if (c < last - 1e-13 * (1.0 + fabs(last))) {
            L->index[L->vertices] = i;
            L->level[L->vertices] = c;
            ++L->vertices;
        }
    }
    for (size_t k = 0; k + 1 < L->vertices; ++k) {
        const double *v0 = L->trace + 2 * L->index[k];
        const double *v1 = L->trace + 2 * L->index[k + 1];
        L->arclength += norm2(v1[0] - v0[0], v1[1] - v0[1]);
    }
    if (opt.has_walls) {
        memcpy(L->w, opt.wall, sizeof(L->w));
        L->have_w = 1;
        L->linked = 1;
        L->edge = 1;
    }
    *ladder = L;
    return SPONG_EXACT_OK;
}

static int ladder_done(const spong_ladder *L) {
    return L->too_short || L->next + 1 >= L->vertices;
}

/* A proved fan cell as a piece of the cell under way. */
/* Hull of the Bezier points of n arcs, joined to lo, hi. */
static void box_hull(const double *arc, size_t n, double lo[2], double hi[2]) {
    for (size_t i = 0; i < n; ++i, arc += 8)
        for (int j = 0; j < 2; ++j) {
            const double c[4] = {arc[j], arc[j] + arc[2 + j] / 3.0,
                                 arc[4 + j] - arc[6 + j] / 3.0, arc[4 + j]};
            for (int k = 0; k < 4; ++k) {
                if (c[k] < lo[j])
                    lo[j] = c[k];
                if (c[k] > hi[j])
                    hi[j] = c[k];
            }
        }
}

/* One box around the hull, with the travel margin f of its travel extent. */
static int box_try(spong_ladder *L, int32_t lateral, int top_highest,
                   const spong_ladder_piece *q, const double *arcs, size_t count,
                   const double hlo[2], const double hhi[2], double f,
                   spong_box_request *rq, spong_box_result *res) {
    const int la = lateral, tr = 1 - lateral;
    const double wl = hhi[la] - hlo[la], wt = hhi[tr] - hlo[tr];
    memset(res, 0, sizeof(*res));
    if (!(wt > 0.0) || !(wl >= 0.0))
        return SPONG_EXACT_OK;
    const double ml = 0.25 * wl + wt / 64.0, mt = f * wt;
    spong_fence_policy policy;
    memset(&policy, 0, sizeof(policy));
    policy.max_depth = L->fan.max_depth;
    memset(rq, 0, sizeof(*rq));
    rq->lateral = lateral;
    rq->top_highest = top_highest;
    rq->lo[la] = hlo[la] - ml;
    rq->hi[la] = hhi[la] + ml;
    rq->lo[tr] = hlo[tr] - mt;
    rq->hi[tr] = hhi[tr] + mt;
    memcpy(rq->top, q->start, sizeof(rq->top));
    memcpy(rq->bottom, q->end, sizeof(rq->bottom));
    int status = spong_fence_plan_box(L->plan, rq, arcs, count, &policy, res);
    L->box_tests += res->tests;
    if (status == SPONG_EXACT_INVALID_ARGUMENT) {
        res->proved = 0;
        status = SPONG_EXACT_OK;
    }
    return status;
}

static void box_keep(spong_ladder *L, spong_ladder_piece *q,
                     const spong_box_request *rq, const spong_box_result *res,
                     int32_t tie, int32_t lead) {
    q->box_lateral = rq->lateral;
    q->box_sign = res->sign;
    q->box_other = res->lateral_sign;
    q->box_tie = tie;
    q->box_lead = lead;
    memcpy(q->box_lo, rq->lo, sizeof(q->box_lo));
    memcpy(q->box_hi, rq->hi, sizeof(q->box_hi));
    ++L->boxes;
    if (tie == SPONG_BOX_SAME)
        ++L->box_same;
    if (tie == SPONG_BOX_FLIP)
        ++L->box_flips;
}

/* The box of the fan piece p; prev is the piece accepted before it, if any. */
static int fan_box(spong_ladder *L, piece *p, const piece *prev) {
    static const double TRAVEL[4] = {0.0625, 0.25, 1.0, 4.0};
    spong_ladder_piece *q = &p->info;
    q->box_lateral = -1;
    const size_t n = (size_t)q->arcs[0] + (size_t)q->arcs[1];
    if (q->arcs[0] == 0 || q->arcs[1] == 0)
        return SPONG_EXACT_OK;
    const spong_ladder_piece *r = prev != NULL ? &prev->info : NULL;
    const int tied = r != NULL && r->kind == SPONG_PIECE_FAN &&
                     q->origin == SPONG_ORIGIN_FAN && r->box_lateral >= 0 &&
                     r->arcs[0] > 0 && r->arcs[1] > 0 &&
                     memcmp(r->end, q->start, sizeof(q->start)) == 0;
    double *buf = (double *)malloc(8 * (n + 2) * sizeof(double));
    if (buf == NULL)
        return SPONG_EXACT_ALLOCATION_FAILURE;
    memcpy(buf, p->arc, 8 * n * sizeof(double));
    double lo[2] = {HUGE_VAL, HUGE_VAL}, hi[2] = {-HUGE_VAL, -HUGE_VAL};
    box_hull(buf, n, lo, hi);
    spong_box_request rq;
    spong_box_result res;
    int status = SPONG_EXACT_OK;
    if (tied) {
        memcpy(buf + 8 * n, prev->arc + 8 * ((size_t)r->arcs[0] - 1),
               8 * sizeof(double));
        memcpy(buf + 8 * (n + 1),
               prev->arc + 8 * ((size_t)r->arcs[0] + (size_t)r->arcs[1] - 1),
               8 * sizeof(double));
        double xlo[2] = {lo[0], lo[1]}, xhi[2] = {hi[0], hi[1]};
        box_hull(buf + 8 * n, 2, xlo, xhi);
        for (int i = 0; i < 4; ++i) {
            status = box_try(L, r->box_lateral, 1, q, buf, n + 2, xlo, xhi,
                             TRAVEL[i], &rq, &res);
            if (status != SPONG_EXACT_OK)
                goto done;
            if (res.proved && res.sign == r->box_sign) {
                box_keep(L, q, &rq, &res, SPONG_BOX_SAME, 0);
                goto done;
            }
        }
        const int32_t other = 1 - r->box_lateral;
        const int t2 = 1 - other;           /* the new travel coordinate */
        for (int i = 0; i < 4 && r->box_other != 0; ++i) {
            status = box_try(L, other, 1, q, buf, n + 2, xlo, xhi, TRAVEL[i],
                             &rq, &res);
            if (status != SPONG_EXACT_OK)
                goto done;
            if (res.proved && res.sign == r->box_other &&
                rq.lo[t2] <= r->box_hi[t2] && r->box_lo[t2] <= rq.hi[t2]) {
                box_keep(L, q, &rq, &res, SPONG_BOX_FLIP,
                         res.top_order > 0 ? 2 : res.top_order < 0 ? 1 : 0);
                goto done;
            }
        }
    }
    for (int i = 0; i < 4; ++i)
        for (int32_t lateral = 0; lateral < 2; ++lateral) {
            status = box_try(L, lateral, 0, q, buf, n, lo, hi, TRAVEL[i], &rq,
                             &res);
            if (status != SPONG_EXACT_OK)
                goto done;
            if (res.proved) {
                box_keep(L, q, &rq, &res, SPONG_BOX_NONE, 0);
                goto done;
            }
        }
done:
    free(buf);
    return status;
}

/* The chart in which the fan piece p, alone, is proved with straight rungs. */
static int fan_straight(spong_ladder *L, piece *p, const piece *prev) {
    spong_ladder_piece *q = &p->info;
    q->straight_lateral = -1;
    q->straight_sign = 0;
    if (q->arcs[0] == 0 || q->arcs[1] == 0)
        return SPONG_EXACT_OK;
    int32_t order[3] = {-1, -1, -1};
    int n = 0;
    if (prev != NULL && prev->info.kind == SPONG_PIECE_FAN &&
        prev->info.straight_lateral >= 0)
        order[n++] = prev->info.straight_lateral;
    if (q->box_lateral >= 0 && (n == 0 || order[0] != q->box_lateral))
        order[n++] = q->box_lateral;
    for (int32_t c = 0; c < 2; ++c) {
        int seen = 0;
        for (int i = 0; i < n; ++i)
            seen |= order[i] == c;
        if (!seen)
            order[n++] = c;
    }
    spong_fence_policy policy;
    memset(&policy, 0, sizeof(policy));
    policy.max_depth = L->fan.max_depth;
    for (int i = 0; i < n; ++i) {
        spong_straight_result res;
        int status = spong_fence_plan_straight(
            L->plan, order[i], p->arc, q->arcs[0],
            p->arc + 8 * (size_t)q->arcs[0], q->arcs[1], &policy, &res);
        L->straight_tests += res.tests;
        if (status == SPONG_EXACT_INVALID_ARGUMENT)
            continue;
        if (status != SPONG_EXACT_OK)
            return status;
        if (res.proved) {
            q->straight_lateral = order[i];
            q->straight_sign = res.sign;
            ++L->straight;
            break;
        }
    }
    return SPONG_EXACT_OK;
}

static int keep_fan(spong_ladder *L, int32_t origin, const double right[2],
                    const double left[2], double level,
                    const spong_fan_cell *fan) {
    const size_t count = (size_t)fan->arcs[0] + (size_t)fan->arcs[1];
    if (8 * count > L->arc_room)
        return SPONG_EXACT_INVALID_ARGUMENT;
    piece *p = piece_new(L);
    if (p == NULL)
        return SPONG_EXACT_ALLOCATION_FAILURE;
    if (count > 0) {
        p->arc = (double *)malloc(8 * count * sizeof(double));
        if (p->arc == NULL)
            return SPONG_EXACT_ALLOCATION_FAILURE;
        memcpy(p->arc, L->arc_work, 8 * count * sizeof(double));
    }
    p->info.kind = SPONG_PIECE_FAN;
    p->info.origin = origin;
    p->info.cell = (uint32_t)L->next;
    p->info.level = level;
    p->info.start[0][0] = right[0];
    p->info.start[0][1] = right[1];
    p->info.start[1][0] = left[0];
    p->info.start[1][1] = left[1];
    memcpy(p->info.end, fan->end, sizeof(p->info.end));
    p->info.eps = fan->eps;
    p->info.substeps = fan->substeps;
    p->info.arcs[0] = fan->arcs[0];
    p->info.arcs[1] = fan->arcs[1];
    int status = fan_box(
        L, p, L->piece_count > 0 ? &L->pieces[L->piece_count - 1] : NULL);
    if (status == SPONG_EXACT_OK)
        status = fan_straight(
            L, p, L->piece_count > 0 ? &L->pieces[L->piece_count - 1] : NULL);
    if (status == SPONG_EXACT_OK && count > 0) {
        /* the b-values of the walls, a little wider than their hull */
        double lo[2] = {HUGE_VAL, HUGE_VAL}, hi[2] = {-HUGE_VAL, -HUGE_VAL};
        spong_fence_policy policy;
        int32_t sign = 0;
        memset(&policy, 0, sizeof(policy));
        policy.max_depth = L->fan.max_depth;
        box_hull(p->arc, count, lo, hi);
        const double pad = (hi[1] - lo[1]) / 64.0;
        p->info.free_b[0] = lo[1] - pad;
        p->info.free_b[1] = hi[1] + pad;
        status = spong_fence_plan_free(L->plan, p->info.free_b[0], p->info.free_b[1],
                                       &policy, &sign);
        p->info.free = status == SPONG_EXACT_OK && sign != 0;
        if (status == SPONG_EXACT_INVALID_ARGUMENT)
            status = SPONG_EXACT_OK;
    }
    if (status != SPONG_EXACT_OK) {
        piece_release(p);
        return status;
    }
    ++L->piece_count;
    return SPONG_EXACT_OK;
}

static int fan_try(spong_ladder *L, int32_t origin, const double right[2],
                   const double left[2], double level, spong_fan_cell *fan) {
    int status = spong_fan_cell_propose(&L->field, L->plan, right, left, level,
                                        &L->fan, L->arc_work, L->arc_room, fan);
    L->tests += fan->tests;
    if (status == SPONG_EXACT_OK && fan->outcome == SPONG_FAN_PROVED)
        status = keep_fan(L, origin, right, left, level, fan);
    return status;
}

/* A proved graph cell as a piece of the cell under way. */
static int keep_graph(spong_ladder *L, int32_t origin, int32_t kind, int chart,
                      const double v0[2], const double v1[2],
                      const double *points, const spong_graph_cell *cell) {
    piece *p = piece_new(L);
    if (p == NULL)
        return SPONG_EXACT_ALLOCATION_FAILURE;
    int status = spong_graph_record_slopes(L->record, p->info.slope);
    for (int32_t i = 0; i < 3 && status == SPONG_EXACT_OK; ++i)
        status = spong_graph_record_decimal(L->record, i, &p->text[2 * i],
                                            &p->text[2 * i + 1]);
    if (status != SPONG_EXACT_OK) {
        piece_release(p);
        return status;
    }
    p->info.kind = SPONG_PIECE_GRAPH;
    p->info.box_lateral = -1;
    p->info.straight_lateral = -1;
    p->info.origin = origin;
    p->info.cell = (uint32_t)L->next;
    p->info.chart = chart;
    p->info.entry = kind;
    p->info.extended = cell->extended;
    p->info.v0[0] = v0[0];
    p->info.v0[1] = v0[1];
    p->info.v1[0] = v1[0];
    p->info.v1[1] = v1[1];
    if (kind == SPONG_GRAPH_WINDOW || kind == SPONG_GRAPH_EDGE)
        memcpy(p->info.point, points, sizeof(p->info.point));
    memcpy(p->info.upper, cell->upper, sizeof(p->info.upper));
    memcpy(p->info.lower, cell->lower, sizeof(p->info.lower));
    p->info.free = cell->free;
    p->info.free_b[0] = cell->free_lo;
    p->info.free_b[1] = cell->free_hi;
    ++L->piece_count;
    return SPONG_EXACT_OK;
}

/* One graph cell from v0 to v1; what cannot be read counts as not proved. */
static int graph_try(spong_ladder *L, const double v0[2], const double v1[2],
                     int chart, const graph_entry *entry, spong_graph_cell *cell) {
    int32_t kind = entry->kind;
    const int32_t origin =
        kind == ENTRY_STATE ? SPONG_ORIGIN_GRAPH
        : kind == SPONG_GRAPH_EDGE ? SPONG_ORIGIN_WALLS
        : kind == SPONG_GRAPH_WINDOW ? SPONG_ORIGIN_FAN : SPONG_ORIGIN_SEED;
    if (kind == ENTRY_STATE)
        kind = entry->chart == chart ? SPONG_GRAPH_CONTINUE : SPONG_GRAPH_WINDOW;
    int status = spong_graph_cell_propose(
        &L->field, L->plan, v0, v1, chart, kind, entry->point, entry->scale,
        L->width, L->fan.max_depth, L->record, cell);
    L->tests += cell->tests;
    if (status == SPONG_EXACT_INVALID_ARGUMENT) {
        cell->proved = 0;
        status = SPONG_EXACT_OK;
    }
    if (status == SPONG_EXACT_OK && cell->proved)
        status = keep_graph(L, origin, kind, chart, v0, v1, entry->point, cell);
    return status;
}

static int chart_of(const double v0[2], const double v1[2]) {
    return fabs(v1[1] - v0[1]) >= fabs(v1[0] - v0[0]) ? 1 : 0;
}

/*
 * Graph cells from trace vertex i0 to i1: one cell if it passes, else the
 * span is halved at an intermediate trace vertex and each half tried in
 * turn, the second entered through the exit of the first.
 */
static int graph_span(spong_ladder *L, size_t i0, size_t i1,
                      const graph_entry *entry, unsigned depth,
                      graph_result *out) {
    const double *v0 = L->trace + 2 * i0, *v1 = L->trace + 2 * i1;
    const int chart = chart_of(v0, v1);
    const size_t mark = L->piece_count;
    out->proved = 0;
    int status = graph_try(L, v0, v1, chart, entry, &out->cell);
    if (status != SPONG_EXACT_OK)
        return status;
    if (out->cell.proved) {
        out->proved = 1;
        out->chart = chart;
        out->entry_gap = out->cell.entry_gap;
        return status;
    }
    if (i1 - i0 < 2 || depth >= SPAN_DEPTH)
        return status;
    const size_t mid = (i0 + i1) / 2;
    graph_result left;
    status = graph_span(L, i0, mid, entry, depth + 1, &left);
    if (status != SPONG_EXACT_OK || !left.proved)
        return status;
    graph_entry state;
    memset(&state, 0, sizeof(state));
    state.kind = ENTRY_STATE;
    state.chart = left.chart;
    state.point[0] = left.cell.upper[0];
    state.point[1] = left.cell.upper[1];
    state.point[2] = left.cell.lower[0];
    state.point[3] = left.cell.lower[1];
    status = graph_span(L, mid, i1, &state, depth + 1, out);
    if (status == SPONG_EXACT_OK && out->proved)
        out->entry_gap = left.entry_gap;
    else
        pieces_cut(L, mark);       /* the first half leads nowhere */
    return status;
}

/* The two exit points of a graph cell as right and left walls. */
static void sides(const spong_field *field, const double upper[2],
                  const double lower[2], double out[2][2]) {
    SPONG_FP_EXACT
    double mid[2], f[2];
    mid[0] = 0.5 * (upper[0] + lower[0]);
    mid[1] = 0.5 * (upper[1] + lower[1]);
    descent(field, mid, f);
    double d0 = upper[0] - lower[0], d1 = upper[1] - lower[1];
    const double *right = lower, *left = upper;
    if (f[0] * d1 - f[1] * d0 < 0.0) {
        right = upper;
        left = lower;
    }
    out[0][0] = right[0];
    out[0][1] = right[1];
    out[1][0] = left[0];
    out[1][1] = left[1];
}

static double window_gap(const double right[2], const double left[2]) {
    SPONG_FP_EXACT
    return norm2(right[0] - left[0], right[1] - left[1]);
}

/* A proved fan cell: its ends are the walls now. */
static void take_fan(spong_ladder *L, const spong_fan_cell *fan) {
    SPONG_FP_EXACT
    memcpy(L->w, fan->end, sizeof(L->w));
    L->have_w = 1;
    ++L->fan_cells;
    ++L->run.fan;
    for (int i = 0; i < 7; ++i)
        if (FAN_EPS[i] == fan->eps)
            ++L->eps_count[i];
    if (fan->eps > L->run.max_eps)
        L->run.max_eps = fan->eps;
    L->run.widening += fan->grown;
}

static void close_run(spong_ladder *L, double gap_now) {
    if (L->run_open && L->run.cells > 0) {
        L->run.exit_gap = gap_now;
        L->runs[L->run_count++] = L->run;
    }
    L->run_open = 0;
}

static int ladder_cell(spong_ladder *L) {
    SPONG_FP_EXACT
    const size_t k = L->next;
    const double *v0 = L->trace + 2 * L->index[k];
    const double *v1 = L->trace + 2 * L->index[k + 1];
    const double level = L->level[k + 1];
    const double h = norm2(v1[0] - v0[0], v1[1] - v0[1]);
    int chart = chart_of(v0, v1);
    if (!L->run_open) {
        memset(&L->run, 0, sizeof(L->run));
        L->run.first = (uint32_t)k;
        L->run.top_level = L->level[k];
        L->run_open = 1;
        L->run_has_entry = 0;
    }
    spong_fan_cell fan;
    int have_fan = 0, why = SPONG_LADDER_BREAK_CARRY, status;
    double gap_in = 0.0, exits[2][2];

    /* the fan, from the current walls or from a new seed */
    if (!L->have_g && !L->have_w) {
        double f[2], n[2], seed[2][2];
        descent(&L->field, v0, f);
        double d0 = L->gap * transverse_scale(&L->field, v0, h);
        for (int s = 0; s < 2; ++s) {
            outward(f, s == 0 ? 1 : -1, n);
            seed[s][0] = v0[0] + d0 * n[0];
            seed[s][1] = v0[1] + d0 * n[1];
        }
        /* no seed where the field vanishes at the vertex: the graph chart
           is tried without one */
        if (finite2(seed[0]) && finite2(seed[1])) {
            memcpy(L->w, seed, sizeof(L->w));
            L->have_w = 1;
        }
    }
    if (!L->have_g && L->have_w) {
        gap_in = window_gap(L->w[0], L->w[1]);
        if (!L->run_has_entry) {
            L->run.entry_gap = gap_in;
            L->run_has_entry = 1;
        }
        status = fan_try(L, L->edge ? SPONG_ORIGIN_WALLS
                            : L->linked ? SPONG_ORIGIN_FAN : SPONG_ORIGIN_SEED,
                         L->w[0], L->w[1], level, &fan);
        if (status != SPONG_EXACT_OK)
            return status;
        if (fan.outcome == SPONG_FAN_PROVED)
            have_fan = 1;
        else
            why = fan.outcome == SPONG_FAN_NO_CARRY ? SPONG_LADDER_BREAK_CARRY
                                                    : SPONG_LADDER_BREAK_TEST;
    }
    if (have_fan) {
        take_fan(L, &fan);
        if (window_gap(L->w[0], L->w[1]) < 0.5 * gap_in)
            ++L->stiff;
        memcpy(exits, L->w, sizeof(exits));
    } else {
        /* the graph chart: continue it, or take the fan's window across */
        graph_entry entry;
        memset(&entry, 0, sizeof(entry));
        if (L->have_g) {
            entry.kind = ENTRY_STATE;
            entry.chart = L->g_chart;
            entry.point[0] = L->g_upper[0];
            entry.point[1] = L->g_upper[1];
            entry.point[2] = L->g_lower[0];
            entry.point[3] = L->g_lower[1];
        } else if (L->have_w && (L->edge || L->linked)) {
            entry.kind = L->edge ? SPONG_GRAPH_EDGE : SPONG_GRAPH_WINDOW;
            entry.point[0] = L->w[0][0];
            entry.point[1] = L->w[0][1];
            entry.point[2] = L->w[1][0];
            entry.point[3] = L->w[1][1];
        } else {
            entry.kind = SPONG_GRAPH_FRESH;
            entry.scale = transverse_scale(&L->field, v0, h);
        }
        graph_result got;
        got.proved = 0;
        if (entry.kind == SPONG_GRAPH_WINDOW && k >= 1) {
            /* Take the fan's window into a graph cell that starts one
               vertex back, so that the window lies over the cell and the
               interpolant is not extrapolated to reach it. */
            const double *back = L->trace + 2 * L->index[k - 1];
            const int wide = chart_of(back, v1);
            status = graph_try(L, back, v1, wide, &entry, &got.cell);
            if (status != SPONG_EXACT_OK)
                return status;
            if (got.cell.proved) {
                got.proved = 1;
                got.chart = wide;
                got.entry_gap = got.cell.entry_gap;
            }
        }
        if (!got.proved) {
            status = graph_span(L, L->index[k], L->index[k + 1], &entry, 0, &got);
            if (status != SPONG_EXACT_OK)
                return status;
        }
        if (!got.proved && L->have_g) {
            /* hand the graph window back to the fan */
            double wg[2][2];
            sides(&L->field, L->g_upper, L->g_lower, wg);
            status = fan_try(L, SPONG_ORIGIN_GRAPH, wg[0], wg[1], level, &fan);
            if (status != SPONG_EXACT_OK)
                return status;
            if (fan.outcome == SPONG_FAN_PROVED) {
                have_fan = 1;
                take_fan(L, &fan);
                L->have_g = 0;
                ++L->handoffs;
                memcpy(exits, L->w, sizeof(exits));
            }
        }
        if (!got.proved && !have_fan) {
            spong_ladder_break *brk = &L->breaks[L->break_count++];
            brk->cell = (uint32_t)k;
            brk->reason = L->have_g ? SPONG_LADDER_BREAK_GRAPH : why;
            brk->chart = chart;
            brk->a = v0[0];
            brk->b = v0[1];
            close_run(L, L->have_w ? window_gap(L->w[0], L->w[1])
                                   : (L->have_g ? L->g_gap : 0.0));
            L->have_w = 0;
            L->have_g = 0;
            L->linked = 0;
            L->edge = 0;
            ++L->next;
            return SPONG_EXACT_OK;
        }
        if (got.proved) {
            chart = got.chart;
            if (entry.kind == SPONG_GRAPH_WINDOW ||
                (entry.kind == ENTRY_STATE && entry.chart != chart))
                ++L->handoffs;
            if (!L->run_has_entry) {
                L->run.entry_gap = got.entry_gap;
                L->run_has_entry = 1;
            }
            L->g_chart = chart;
            L->g_gap = got.cell.exit_gap;
            memcpy(L->g_upper, got.cell.upper, sizeof(L->g_upper));
            memcpy(L->g_lower, got.cell.lower, sizeof(L->g_lower));
            L->have_g = 1;
            L->have_w = 0;
            ++L->graph_cells;
            ++L->run.graph;
            sides(&L->field, got.cell.upper, got.cell.lower, exits);
        }
    }
    ++L->proved;
    if (L->edge)
        L->first_cell = have_fan ? 1 : 2;
    L->linked = 1;
    L->edge = 0;
    ++L->run.cells;
    L->run.last = (uint32_t)k;
    L->run.length += h;
    L->run.bottom_level = level;
    memcpy(L->run.exit, exits, sizeof(exits));
    /* is the trace vertex between the two exit points? */
    double f[2];
    descent(&L->field, v1, f);
    ++L->seen;
    double l0 = v1[0] - exits[1][0], l1 = v1[1] - exits[1][1];
    double r0 = exits[0][0] - v1[0], r1 = exits[0][1] - v1[1];
    if (f[0] * l1 - f[1] * l0 <= 0.0 && f[0] * r1 - f[1] * r0 <= 0.0)
        ++L->inside;
    ++L->next;
    return SPONG_EXACT_OK;
}

int spong_ladder_advance(spong_ladder *L, uint32_t cells, int32_t *done) {
    if (L == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    for (uint32_t i = 0;
         i < cells && L->status == SPONG_EXACT_OK && !ladder_done(L); ++i)
        L->status = ladder_cell(L);
    if (done != NULL)
        *done = ladder_done(L);
    return L->status;
}

static int open_run_counts(const spong_ladder *L) {
    return L->run_open && L->run.cells > 0;
}

int spong_ladder_get_run(const spong_ladder *L, uint32_t index,
                         spong_ladder_run *out) {
    if (L == NULL || out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    if (index < L->run_count) {
        *out = L->runs[index];
        return SPONG_EXACT_OK;
    }
    if (index == L->run_count && open_run_counts(L)) {
        *out = L->run;
        out->exit_gap = window_gap(L->run.exit[0], L->run.exit[1]);
        return SPONG_EXACT_OK;
    }
    return SPONG_EXACT_INVALID_ARGUMENT;
}

int spong_ladder_get_break(const spong_ladder *L, uint32_t index,
                           spong_ladder_break *out) {
    if (L == NULL || out == NULL || index >= L->break_count)
        return SPONG_EXACT_INVALID_ARGUMENT;
    *out = L->breaks[index];
    return SPONG_EXACT_OK;
}

int spong_ladder_get_piece(const spong_ladder *L, uint32_t index,
                           spong_ladder_piece *out) {
    if (L == NULL || out == NULL || index >= L->piece_count)
        return SPONG_EXACT_INVALID_ARGUMENT;
    const piece *p = &L->pieces[index];
    *out = p->info;
    out->arc = p->arc;
    out->t_in[0] = p->text[0];
    out->t_in[1] = p->text[1];
    out->e_in[0] = p->text[2];
    out->e_in[1] = p->text[3];
    out->e_out[0] = p->text[4];
    out->e_out[1] = p->text[5];
    return SPONG_EXACT_OK;
}

int spong_ladder_summarize(const spong_ladder *L, spong_ladder_summary *out) {
    SPONG_FP_EXACT
    if (L == NULL || out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    memset(out, 0, sizeof(*out));
    out->status = L->status;
    out->too_short = L->too_short;
    out->done = ladder_done(L);
    out->first_cell = L->first_cell;
    out->vertices = (uint32_t)L->vertices;
    out->cells = (uint32_t)L->next;
    out->proved = L->proved;
    out->fan_cells = L->fan_cells;
    out->graph_cells = L->graph_cells;
    out->handoffs = L->handoffs;
    out->collapse_cells = L->stiff;
    out->runs = (uint32_t)L->run_count + (open_run_counts(L) ? 1u : 0u);
    out->breaks = (uint32_t)L->break_count;
    out->pieces = (uint32_t)L->piece_count;
    out->boxes = L->boxes;
    out->box_same = L->box_same;
    out->box_flips = L->box_flips;
    out->box_tests = L->box_tests;
    out->straight = L->straight;
    out->straight_tests = L->straight_tests;
    memcpy(out->eps_count, L->eps_count, sizeof(out->eps_count));
    out->inside = L->inside;
    out->seen = L->seen;
    out->tests = L->tests;
    if (L->vertices > 0) {
        out->top_level = L->level[0];
        out->bottom_level = L->level[L->vertices - 1];
    }
    out->arclength = L->arclength;
    for (uint32_t i = 0; i < out->runs; ++i) {
        const spong_ladder_run *r = i < L->run_count ? &L->runs[i] : &L->run;
        out->widening += r->widening;
        if (r->length > out->longest_run)
            out->longest_run = r->length;
    }
    return SPONG_EXACT_OK;
}
