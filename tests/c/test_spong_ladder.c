#include "spong/spong_ladder.h"

#include <assert.h>
#include <math.h>
#include <string.h>

/* A = 1 + b^2, B = b, C = 1: L = 1 - 2ab + a^2 (1 + b^2), one critical
   point, the saddle at the origin; the unstable branches run out along the
   backbone a = b/(1 + b^2). */
static const double A[] = {1.0, 0.0, 1.0}, Ap[] = {0.0, 2.0}, App[] = {2.0};
static const double B[] = {0.0, 1.0}, Bp[] = {1.0}, Bpp[] = {0.0};
static const double N[] = {0.0}, Np[] = {0.0};

enum { TRACE = 160 };

static int same_run(const spong_ladder_run *x, const spong_ladder_run *y) {
    return x->first == y->first && x->last == y->last && x->cells == y->cells &&
           x->fan == y->fan && x->graph == y->graph &&
           x->max_eps == y->max_eps && x->widening == y->widening &&
           x->length == y->length && x->entry_gap == y->entry_gap &&
           x->exit_gap == y->exit_gap && x->top_level == y->top_level &&
           x->bottom_level == y->bottom_level &&
           memcmp(x->exit, y->exit, sizeof(x->exit)) == 0;
}

int main(void) {
    spong_field field;
    memset(&field, 0, sizeof(field));
    field.A = A;     field.nA = 3;
    field.Ap = Ap;   field.nAp = 2;
    field.App = App; field.nApp = 1;
    field.B = B;     field.nB = 2;
    field.Bp = Bp;   field.nBp = 1;
    field.Bpp = Bpp; field.nBpp = 1;
    field.N = N;     field.nN = 1;
    field.Np = Np;   field.nNp = 1;
    field.C = 1.0;

    const char *a_text[] = {"1", "0", "1"};
    const char *b_text[] = {"0", "1"};
    spong_fence_plan *plan = 0;
    assert(spong_fence_plan_create_decimal(
        a_text, 3, "1", b_text, 2, "1", &plan) == SPONG_EXACT_OK);

    /* an orbit by the stepper: each step drops the loss by |F|^2 / 50 */
    double trace[2 * TRACE];
    size_t count = 1;
    trace[0] = 0.3;
    trace[1] = 0.6;
    while (count < TRACE) {
        double g[2], next[2];
        const double *q = trace + 2 * (count - 1);
        spong_field_gradient(&field, q[0], q[1], g);
        double g2 = g[0] * g[0] + g[1] * g[1];
        if (!(g2 > 1e-18) ||
            !spong_potential_step(&field, q, -0.02 * g2, 6, next) ||
            !isfinite(next[0]) || !isfinite(next[1]))
            break;
        trace[2 * count] = next[0];
        trace[2 * count + 1] = next[1];
        ++count;
    }
    assert(count > 40);
    for (size_t i = 1; i < count; ++i)
        assert(spong_field_loss(&field, trace[2 * i], trace[2 * i + 1]) <
               spong_field_loss(&field, trace[2 * i - 2], trace[2 * i - 1]));

    /* ---- the fan cell ---- */
    spong_fan_policy fan_policy;
    spong_fan_policy_default(&fan_policy);
    assert(fan_policy.order == 6 && fan_policy.max_depth == 10);
    double g[2];
    spong_field_gradient(&field, trace[0], trace[1], g);
    double r = sqrt(g[0] * g[0] + g[1] * g[1]);
    /* F = -g; the right-hand normal of F is (F_b, -F_a)/|F| */
    double nr[2] = {-g[1] / r, g[0] / r};
    double right[2] = {trace[0] + 1e-4 * nr[0], trace[1] + 1e-4 * nr[1]};
    double left[2] = {trace[0] - 1e-4 * nr[0], trace[1] - 1e-4 * nr[1]};
    double level = spong_field_loss(&field, trace[8], trace[9]);
    double arcs[8 * 64];
    spong_fan_cell cell;
    assert(spong_fan_cell_propose(&field, plan, right, left, level, &fan_policy,
                                  arcs, 8 * 64, &cell) == SPONG_EXACT_OK);
    assert(cell.status == SPONG_EXACT_OK && cell.outcome == SPONG_FAN_PROVED);
    assert(cell.substeps >= 2 && cell.eps >= 1e-8 && cell.eps <= 1e-2);
    assert(cell.arcs[0] >= 2 && cell.arcs[1] >= 2);
    assert(cell.tests >= 2 * (cell.arcs[0] + cell.arcs[1]));
    assert(arcs[0] == right[0] && arcs[1] == right[1]);
    assert(arcs[8 * cell.arcs[0]] == left[0] && arcs[8 * cell.arcs[0] + 1] == left[1]);
    for (int s = 0; s < 2; ++s) {
        assert(isfinite(cell.end[s][0]) && isfinite(cell.end[s][1]));
        /* a wall ends within its opening of the level */
        assert(fabs(spong_field_loss(&field, cell.end[s][0], cell.end[s][1]) - level) < 1e-3);
    }
    assert(cell.grown >= 0.0);
    spong_fan_cell again;
    assert(spong_fan_cell_propose(&field, plan, right, left, level, 0, 0, 0,
                                  &again) == SPONG_EXACT_OK);
    assert(memcmp(again.end, cell.end, sizeof(cell.end)) == 0 &&
           again.eps == cell.eps && again.tests == cell.tests);

    /* nothing is proved from what is not a number */
    double bad[2] = {NAN, 0.6};
    assert(spong_fan_cell_propose(&field, plan, bad, left, level, 0, 0, 0,
                                  &cell) == SPONG_EXACT_OK);
    assert(cell.outcome == SPONG_FAN_NO_CARRY && cell.tests == 0);
    assert(spong_fan_cell_propose(&field, plan, right, left, NAN, 0, 0, 0,
                                  &cell) == SPONG_EXACT_OK);
    assert(cell.outcome == SPONG_FAN_NO_CARRY && cell.tests == 0);
    /* a level no orbit reaches (the loss is bounded below by 0) */
    assert(spong_fan_cell_propose(&field, plan, right, left, -1e9, 0, 0, 0,
                                  &cell) == SPONG_EXACT_OK);
    assert(cell.outcome != SPONG_FAN_PROVED);
    /* vertices already below the level: no arc, nothing to test */
    assert(spong_fan_cell_propose(&field, plan, right, left, level + 10.0, 0, 0,
                                  0, &cell) == SPONG_EXACT_OK);
    assert(cell.outcome == SPONG_FAN_PROVED && cell.tests == 0 &&
           cell.arcs[0] == 0 && cell.arcs[1] == 0 &&
           cell.end[0][0] == right[0] && cell.end[1][1] == left[1]);
    fan_policy.order = 5;
    assert(spong_fan_cell_propose(&field, plan, right, left, level, &fan_policy,
                                  0, 0, &cell) == SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_fan_cell_propose(0, plan, right, left, level, 0, 0, 0, &cell) ==
           SPONG_EXACT_INVALID_ARGUMENT);

    /* ---- the exact half-width ---- */
    spong_fence_width *width = 0;
    char *num = 0, *den = 0;
    assert(spong_fence_width_create(&width) == SPONG_EXACT_OK && width != 0);
    assert(spong_fence_width_decimal(width, &num, &den) == SPONG_EXACT_OK);
    assert(strcmp(num, "0") == 0 && strcmp(den, "1") == 0);
    spong_fence_text_free(num);
    spong_fence_text_free(den);
    assert(spong_fence_width_set_decimal(width, "3", "12") == SPONG_EXACT_OK);
    assert(spong_fence_width_decimal(width, &num, &den) == SPONG_EXACT_OK);
    assert(strcmp(num, "1") == 0 && strcmp(den, "4") == 0);
    spong_fence_text_free(num);
    spong_fence_text_free(den);
    assert(spong_fence_width_set_decimal(width, "-1", "4") ==
           SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_fence_width_set_decimal(width, "1", "0") ==
           SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_fence_width_set_decimal(width, "x", 0) ==
           SPONG_EXACT_PARSE_FAILURE);
    spong_fence_width_destroy(width);
    spong_fence_width_destroy(0);

    /* ---- the graph cell ---- */
    assert(spong_fence_width_create(&width) == SPONG_EXACT_OK);
    const double *v0 = trace + 2 * 20, *v1 = trace + 2 * 21, *v2 = trace + 2 * 22;
    int chart = fabs(v1[1] - v0[1]) >= fabs(v1[0] - v0[0]) ? 1 : 0;
    double h = sqrt((v1[0] - v0[0]) * (v1[0] - v0[0]) +
                    (v1[1] - v0[1]) * (v1[1] - v0[1]));
    spong_graph_cell graph;
    /* nothing held: nothing to continue */
    assert(spong_graph_cell_propose(&field, plan, v0, v1, chart,
                                    SPONG_GRAPH_CONTINUE, 0, 0.0, width, 10, 0,
                                    &graph) == SPONG_EXACT_INVALID_ARGUMENT);
    /* what defines a proved cell, exactly */
    spong_graph_record *record = 0;
    double slopes[2] = {0.0, 0.0};
    assert(spong_graph_record_create(&record) == SPONG_EXACT_OK && record != 0);
    assert(spong_graph_record_slopes(record, slopes) ==
           SPONG_EXACT_INVALID_ARGUMENT);       /* nothing proved yet */
    assert(spong_graph_record_decimal(record, SPONG_GRAPH_E_IN, &num, &den) ==
           SPONG_EXACT_INVALID_ARGUMENT && num == 0 && den == 0);
    assert(spong_graph_cell_propose(&field, plan, v0, v1, chart,
                                    SPONG_GRAPH_FRESH, 0, h, width, 10, record,
                                    &graph) == SPONG_EXACT_OK);
    assert(graph.proved == 1 && graph.tests >= 4 && graph.extended == 0);
    assert(spong_graph_record_slopes(record, slopes) == SPONG_EXACT_OK &&
           isfinite(slopes[0]) && isfinite(slopes[1]));
    assert(spong_graph_record_decimal(record, SPONG_GRAPH_T_IN, &num, &den) ==
           SPONG_EXACT_OK);
    assert(strcmp(num, "0") == 0 && strcmp(den, "1") == 0);   /* a fresh cell */
    spong_fence_text_free(num);
    spong_fence_text_free(den);
    assert(spong_graph_record_decimal(record, SPONG_GRAPH_E_IN, &num, &den) ==
           SPONG_EXACT_OK);
    assert(strcmp(num, "0") != 0 && num[0] != '-' && den[0] != '-');
    spong_fence_text_free(num);
    spong_fence_text_free(den);
    {
        /* the exit half-width is the one carried on */
        char *wn = 0, *wd = 0;
        assert(spong_graph_record_decimal(record, SPONG_GRAPH_E_OUT, &num, &den) ==
               SPONG_EXACT_OK);
        assert(spong_fence_width_decimal(width, &wn, &wd) == SPONG_EXACT_OK);
        assert(strcmp(num, wn) == 0 && strcmp(den, wd) == 0);
        spong_fence_text_free(num);
        spong_fence_text_free(den);
        spong_fence_text_free(wn);
        spong_fence_text_free(wd);
    }
    assert(spong_graph_record_decimal(record, 3, &num, &den) ==
           SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_graph_record_decimal(record, SPONG_GRAPH_E_IN, 0, &den) ==
           SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_graph_record_create(0) == SPONG_EXACT_INVALID_ARGUMENT);
    spong_graph_record_destroy(record);
    spong_graph_record_destroy(0);
    const int yi = 1 - chart;
    assert(graph.upper[chart] == v1[chart] && graph.lower[chart] == v1[chart]);
    assert(graph.lower[yi] < v1[yi] && v1[yi] < graph.upper[yi]);
    assert(graph.entry_gap > 0.0 && graph.exit_gap > 0.0);
    assert(fabs((graph.upper[yi] - graph.lower[yi]) - graph.exit_gap) <=
           1e-9 * graph.exit_gap + 1e-15);
    assert(spong_fence_width_decimal(width, &num, &den) == SPONG_EXACT_OK);
    assert(strcmp(num, "0") != 0 && num[0] != '-');
    spong_fence_text_free(num);
    spong_fence_text_free(den);
    double held = graph.exit_gap;
    if ((fabs(v2[1] - v1[1]) >= fabs(v2[0] - v1[0]) ? 1 : 0) == chart) {
        assert(spong_graph_cell_propose(&field, plan, v1, v2, chart,
                                        SPONG_GRAPH_CONTINUE, 0, 0.0, width, 10, 0,
                                        &graph) == SPONG_EXACT_OK);
        if (graph.proved)                 /* it enters with the width held */
            assert(graph.entry_gap == held);
    }
    /* the window of two points either side of the first vertex */
    double pair[4] = {v0[0] + 1e-7 * nr[0], v0[1] + 1e-7 * nr[1],
                      v0[0] - 1e-7 * nr[0], v0[1] - 1e-7 * nr[1]};
    assert(spong_graph_cell_propose(&field, plan, v0, v1, chart,
                                    SPONG_GRAPH_WINDOW, pair, 0.0, width, 10, 0,
                                    &graph) == SPONG_EXACT_OK);
    assert(spong_graph_cell_propose(&field, plan, v0, v1, chart,
                                    SPONG_GRAPH_EDGE, pair, 0.0, width, 10, 0,
                                    &graph) == SPONG_EXACT_OK);
    assert(spong_graph_cell_propose(&field, plan, v0, v1, chart,
                                    SPONG_GRAPH_WINDOW, 0, 0.0, width, 10, 0,
                                    &graph) == SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_graph_cell_propose(&field, plan, v0, v1, 2,
                                    SPONG_GRAPH_FRESH, 0, h, width, 10, 0,
                                    &graph) == SPONG_EXACT_INVALID_ARGUMENT);
    /* no extent in the abscissa: not a cell, no test */
    double flat[2];
    flat[chart] = v0[chart];
    flat[yi] = v0[yi] + 0.01;
    assert(spong_graph_cell_propose(&field, plan, v0, flat, chart,
                                    SPONG_GRAPH_FRESH, 0, h, width, 10, 0,
                                    &graph) == SPONG_EXACT_OK);
    assert(graph.proved == 0 && graph.tests == 0);
    spong_fence_width_destroy(width);

    /* ---- the ladder ---- */
    spong_ladder_options options;
    spong_ladder_options_default(&options);
    assert(options.skip == 600 && options.tail == 40 &&
           options.max_cells == 200 && options.gap == 0.3 &&
           options.has_walls == 0 && options.fan.order == 6);
    options.skip = 0;
    options.tail = 0;
    options.max_cells = 30;
    spong_ladder *ladder = 0, *twin = 0;
    spong_ladder_summary sum, sum2;
    int32_t done = -1;
    assert(spong_ladder_create(&field, plan, trace, count, &options, &ladder) ==
           SPONG_EXACT_OK && ladder != 0);
    assert(spong_ladder_summarize(ladder, &sum) == SPONG_EXACT_OK);
    assert(!sum.too_short && !sum.done && sum.cells == 0 && sum.vertices >= 8 &&
           sum.vertices <= 31 && sum.runs == 0 && sum.breaks == 0);
    assert(sum.top_level > sum.bottom_level && sum.arclength > 0.0);
    assert(spong_ladder_advance(ladder, 3, &done) == SPONG_EXACT_OK && done == 0);
    assert(spong_ladder_summarize(ladder, &sum) == SPONG_EXACT_OK);
    assert(sum.cells == 3 && sum.proved + sum.breaks == 3);
    while (!done)
        assert(spong_ladder_advance(ladder, 7, &done) == SPONG_EXACT_OK);
    assert(spong_ladder_advance(ladder, 7, &done) == SPONG_EXACT_OK && done == 1);
    assert(spong_ladder_summarize(ladder, &sum) == SPONG_EXACT_OK);
    assert(sum.status == SPONG_EXACT_OK && sum.done == 1);
    assert(sum.cells == sum.vertices - 1);
    assert(sum.proved + sum.breaks == sum.cells);
    assert(sum.fan_cells + sum.graph_cells == sum.proved);
    assert(sum.proved > 0 && sum.runs >= 1 && sum.tests > 0);
    assert(sum.seen == sum.proved && sum.inside <= sum.seen);
    assert(sum.first_cell == 0);          /* no wall vertices were handed in */
    uint32_t in_runs = 0, by_angle = 0;
    for (uint32_t i = 0; i < sum.runs; ++i) {
        spong_ladder_run run;
        assert(spong_ladder_get_run(ladder, i, &run) == SPONG_EXACT_OK);
        assert(run.cells > 0 && run.cells == run.fan + run.graph);
        assert(run.last - run.first + 1 == run.cells);
        assert(run.top_level > run.bottom_level && run.length > 0.0);
        assert(run.entry_gap > 0.0 && run.exit_gap >= 0.0);
        assert(isfinite(run.exit[0][0]) && isfinite(run.exit[0][1]) &&
               isfinite(run.exit[1][0]) && isfinite(run.exit[1][1]));
        in_runs += run.cells;
    }
    assert(in_runs == sum.proved);
    for (int i = 0; i < 7; ++i)
        by_angle += sum.eps_count[i];
    assert(by_angle == sum.fan_cells);
    for (uint32_t i = 0; i < sum.breaks; ++i) {
        spong_ladder_break brk;
        assert(spong_ladder_get_break(ladder, i, &brk) == SPONG_EXACT_OK);
        assert(brk.cell < sum.cells && brk.reason >= SPONG_LADDER_BREAK_CARRY &&
               brk.reason <= SPONG_LADDER_BREAK_GRAPH &&
               (brk.chart == 0 || brk.chart == 1));
    }
    /* what it accepted: a fan piece or graph pieces for every proved cell */
    assert(sum.pieces >= sum.proved);
    {
        uint32_t fan_pieces = 0, graph_cells = 0, last_cell = 0, last_graph = 0;
        uint32_t boxed = 0, freed = 0, straight = 0;
        int have_graph = 0;
        for (uint32_t i = 0; i < sum.pieces; ++i) {
            spong_ladder_piece pc;
            assert(spong_ladder_get_piece(ladder, i, &pc) == SPONG_EXACT_OK);
            assert(pc.cell < sum.cells && pc.cell >= last_cell);
            assert(pc.origin >= SPONG_ORIGIN_SEED && pc.origin <= SPONG_ORIGIN_GRAPH);
            if (i == 0)
                assert(pc.origin == SPONG_ORIGIN_SEED);   /* no walls handed in */
            last_cell = pc.cell;
            if (pc.free) {
                /* no critical point over its interval of b: the test again */
                int32_t bn = 0;
                assert(pc.free_b[0] < pc.free_b[1]);
                assert(spong_fence_plan_free(plan, pc.free_b[0], pc.free_b[1], 0, &bn) ==
                       SPONG_EXACT_OK && (bn == 1 || bn == -1));
                ++freed;
            }
            if (pc.kind == SPONG_PIECE_FAN) {
                ++fan_pieces;
                assert(isfinite(pc.level) && pc.eps >= 1e-8 && pc.eps <= 1e-2);
                assert(pc.t_in[0] == 0 && pc.e_out[1] == 0);
                const double *a = pc.arc;
                for (int s = 0; s < 2; ++s) {
                    const double *at = pc.start[s];
                    for (uint32_t j = 0; j < pc.arcs[s]; ++j, a += 8) {
                        assert(a[0] == at[0] && a[1] == at[1]);
                        at = a + 4;
                    }
                    assert(at[0] == pc.end[s][0] && at[1] == pc.end[s][1]);
                }
                assert(pc.box_lateral >= -1 && pc.box_lateral <= 1);
                assert(pc.straight_lateral >= -1 && pc.straight_lateral <= 1);
                if (pc.straight_lateral >= 0) {
                    /* proved with straight rungs: again, from the piece alone */
                    spong_straight_result sr;
                    ++straight;
                    assert(pc.straight_sign == 1 || pc.straight_sign == -1);
                    assert(spong_fence_plan_straight(
                               plan, pc.straight_lateral, pc.arc, pc.arcs[0],
                               pc.arc + 8 * (size_t)pc.arcs[0], pc.arcs[1], 0,
                               &sr) == SPONG_EXACT_OK);
                    assert(sr.proved && sr.sign == pc.straight_sign &&
                           sr.bands >= 2 && sr.tests >= 2 * sr.bands);
                    /* the walls exchanged are not such a piece */
                    assert(spong_fence_plan_straight(
                               plan, pc.straight_lateral,
                               pc.arc + 8 * (size_t)pc.arcs[0], pc.arcs[1],
                               pc.arc, pc.arcs[0], 0, &sr) == SPONG_EXACT_OK);
                    assert(!sr.proved);
                } else {
                    assert(pc.straight_sign == 0);
                }
                if (pc.box_lateral >= 0) {
                    /* its box holds again, from the piece alone */
                    spong_box_request rq;
                    spong_box_result br;
                    ++boxed;
                    assert((pc.box_sign == 1 || pc.box_sign == -1) &&
                           pc.box_tie >= SPONG_BOX_NONE && pc.box_tie <= SPONG_BOX_FLIP &&
                           pc.box_lead >= 0 && pc.box_lead <= 2);
                    assert(pc.box_tie == SPONG_BOX_FLIP || pc.box_lead == 0);
                    assert(pc.box_lo[0] < pc.box_hi[0] && pc.box_lo[1] < pc.box_hi[1]);
                    memset(&rq, 0, sizeof(rq));
                    rq.lateral = pc.box_lateral;
                    rq.top_highest = pc.box_tie != SPONG_BOX_NONE;
                    memcpy(rq.lo, pc.box_lo, sizeof(rq.lo));
                    memcpy(rq.hi, pc.box_hi, sizeof(rq.hi));
                    memcpy(rq.top, pc.start, sizeof(rq.top));
                    memcpy(rq.bottom, pc.end, sizeof(rq.bottom));
                    assert(spong_fence_plan_box(plan, &rq, pc.arc, pc.arcs[0] + pc.arcs[1],
                                                0, &br) == SPONG_EXACT_OK);
                    assert(br.proved && br.sign == pc.box_sign &&
                           br.lateral_sign == pc.box_other && br.tests >= 4);
                    /* and not with its levels exchanged */
                    memcpy(rq.top, pc.end, sizeof(rq.top));
                    memcpy(rq.bottom, pc.start, sizeof(rq.bottom));
                    assert(spong_fence_plan_box(plan, &rq, pc.arc, pc.arcs[0] + pc.arcs[1],
                                                0, &br) == SPONG_EXACT_OK && !br.proved);
                    rq.lateral = 2;
                    assert(spong_fence_plan_box(plan, &rq, pc.arc, 1, 0, &br) ==
                           SPONG_EXACT_INVALID_ARGUMENT);
                }
            } else {
                assert(pc.kind == SPONG_PIECE_GRAPH && pc.arc == 0);
                assert(pc.box_lateral == -1);
                assert((pc.chart == 0 || pc.chart == 1) &&
                       pc.entry >= SPONG_GRAPH_CONTINUE &&
                       pc.entry <= SPONG_GRAPH_FRESH);
                for (int j = 0; j < 2; ++j)
                    assert(pc.t_in[j] != 0 && pc.e_in[j] != 0 && pc.e_out[j] != 0);
                assert(pc.e_in[0][0] != '-' && pc.e_in[0][0] != '0' &&
                       pc.e_out[0][0] != '-' && pc.e_out[0][0] != '0');
                assert(pc.extended == (strcmp(pc.t_in[0], "0") != 0));
                assert(isfinite(pc.slope[0]) && isfinite(pc.slope[1]));
                assert(pc.upper[pc.chart] == pc.v1[pc.chart] &&
                       pc.lower[pc.chart] == pc.v1[pc.chart]);
                assert(pc.straight_lateral == -1);
                if (!have_graph || pc.cell != last_graph)
                    ++graph_cells;
                have_graph = 1;
                last_graph = pc.cell;
            }
        }
        assert(fan_pieces == sum.fan_cells && graph_cells == sum.graph_cells);
        assert(boxed == sum.boxes && sum.box_same + sum.box_flips <= sum.boxes);
        assert(straight == sum.straight && sum.straight <= fan_pieces);
        assert(sum.straight == 0 || sum.straight_tests >= 2 * (uint64_t)sum.straight);
        {
            spong_straight_result sr;
            const double arc[8] = {0.0, 0.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.0};
            assert(spong_fence_plan_straight(plan, 2, arc, 1, arc, 1, 0, &sr) ==
                   SPONG_EXACT_INVALID_ARGUMENT);
            assert(spong_fence_plan_straight(plan, 0, arc, 0, arc, 1, 0, &sr) ==
                   SPONG_EXACT_INVALID_ARGUMENT);
            assert(spong_fence_plan_straight(plan, 0, arc, 1, arc, 1, 0, 0) ==
                   SPONG_EXACT_INVALID_ARGUMENT);
            /* one arc as both walls: the walls start at one travel coordinate */
            assert(spong_fence_plan_straight(plan, 0, arc, 1, arc, 1, 0, &sr) ==
                   SPONG_EXACT_OK && !sr.proved);
        }
        assert(freed > 0);
        {
            int32_t bn = 7;
            assert(spong_fence_plan_free(plan, 1.0, 0.0, 0, &bn) == SPONG_EXACT_OK && bn == 0);
            assert(spong_fence_plan_free(plan, 0.0, 1.0, 0, 0) == SPONG_EXACT_INVALID_ARGUMENT);
            assert(spong_fence_plan_free(0, 0.0, 1.0, 0, &bn) == SPONG_EXACT_INVALID_ARGUMENT);
        }
        assert(sum.boxes == 0 || sum.box_tests >= 4 * (uint64_t)sum.boxes);
        spong_ladder_piece nopiece;
        assert(spong_ladder_get_piece(ladder, sum.pieces, &nopiece) ==
               SPONG_EXACT_INVALID_ARGUMENT);
        assert(spong_ladder_get_piece(0, 0, &nopiece) ==
               SPONG_EXACT_INVALID_ARGUMENT);
        assert(spong_ladder_get_piece(ladder, 0, 0) ==
               SPONG_EXACT_INVALID_ARGUMENT);
    }
    spong_ladder_run none;
    spong_ladder_break nobreak;
    assert(spong_ladder_get_run(ladder, sum.runs, &none) ==
           SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_ladder_get_break(ladder, sum.breaks, &nobreak) ==
           SPONG_EXACT_INVALID_ARGUMENT);

    /* the same input gives the same ladder, however it is advanced */
    assert(spong_ladder_create(&field, plan, trace, count, &options, &twin) ==
           SPONG_EXACT_OK);
    assert(spong_ladder_advance(twin, 1000, &done) == SPONG_EXACT_OK && done == 1);
    assert(spong_ladder_summarize(twin, &sum2) == SPONG_EXACT_OK);
    assert(sum2.cells == sum.cells && sum2.proved == sum.proved &&
           sum2.fan_cells == sum.fan_cells && sum2.tests == sum.tests &&
           sum2.runs == sum.runs && sum2.breaks == sum.breaks &&
           sum2.widening == sum.widening && sum2.arclength == sum.arclength);
    for (uint32_t i = 0; i < sum.runs; ++i) {
        spong_ladder_run x, y;
        assert(spong_ladder_get_run(ladder, i, &x) == SPONG_EXACT_OK);
        assert(spong_ladder_get_run(twin, i, &y) == SPONG_EXACT_OK);
        assert(same_run(&x, &y));
    }
    assert(sum2.pieces == sum.pieces);
    for (uint32_t i = 0; i < sum.pieces; ++i) {
        spong_ladder_piece x, y;
        assert(spong_ladder_get_piece(ladder, i, &x) == SPONG_EXACT_OK);
        assert(spong_ladder_get_piece(twin, i, &y) == SPONG_EXACT_OK);
        assert(x.kind == y.kind && x.origin == y.origin && x.cell == y.cell);
        if (x.kind == SPONG_PIECE_FAN) {
            assert(x.arcs[0] == y.arcs[0] && x.arcs[1] == y.arcs[1] &&
                   memcmp(x.end, y.end, sizeof(x.end)) == 0);
            if (x.arcs[0] + x.arcs[1] > 0)
                assert(memcmp(x.arc, y.arc, 8 * (x.arcs[0] + x.arcs[1]) *
                                                sizeof(double)) == 0);
        } else {
            assert(strcmp(x.e_out[0], y.e_out[0]) == 0 &&
                   strcmp(x.e_out[1], y.e_out[1]) == 0);
        }
    }
    spong_ladder_destroy(twin);
    spong_ladder_destroy(ladder);

    /* wall vertices handed in: the first cell says how they were left */
    options.has_walls = 1;
    memcpy(options.wall[0], right, sizeof(right));
    memcpy(options.wall[1], left, sizeof(left));
    options.skip = 1;
    assert(spong_ladder_create(&field, plan, trace, count, &options, &ladder) ==
           SPONG_EXACT_OK);
    assert(spong_ladder_advance(ladder, 1, &done) == SPONG_EXACT_OK);
    assert(spong_ladder_summarize(ladder, &sum) == SPONG_EXACT_OK);
    assert(sum.cells == 1);
    assert(sum.proved == 1 ? (sum.first_cell == 1 || sum.first_cell == 2)
                           : sum.first_cell == 0);
    if (sum.proved == 1) {
        spong_ladder_piece pc;
        assert(sum.pieces >= 1 &&
               spong_ladder_get_piece(ladder, 0, &pc) == SPONG_EXACT_OK);
        assert(pc.origin == SPONG_ORIGIN_WALLS);
        if (pc.kind == SPONG_PIECE_FAN)
            assert(memcmp(pc.start, options.wall, sizeof(pc.start)) == 0);
        else
            assert(pc.entry == SPONG_GRAPH_EDGE &&
                   memcmp(pc.point, options.wall, sizeof(pc.point)) == 0);
    } else {
        assert(sum.pieces == 0);
    }
    spong_ladder_destroy(ladder);
    /* wall vertices that are not numbers: a break, not a proof */
    options.wall[0][0] = NAN;
    assert(spong_ladder_create(&field, plan, trace, count, &options, &ladder) ==
           SPONG_EXACT_OK);
    assert(spong_ladder_advance(ladder, 1, &done) == SPONG_EXACT_OK);
    assert(spong_ladder_summarize(ladder, &sum) == SPONG_EXACT_OK);
    assert(sum.cells == 1 && sum.proved == 0 && sum.breaks == 1 &&
           sum.first_cell == 0 && sum.runs == 0 && sum.pieces == 0);
    spong_ladder_destroy(ladder);

    /* a stretch too short to ladder */
    options.has_walls = 0;
    options.skip = (uint32_t)count - 5;
    assert(spong_ladder_create(&field, plan, trace, count, &options, &ladder) ==
           SPONG_EXACT_OK);
    assert(spong_ladder_advance(ladder, 4, &done) == SPONG_EXACT_OK && done == 1);
    assert(spong_ladder_summarize(ladder, &sum) == SPONG_EXACT_OK);
    assert(sum.too_short == 1 && sum.done == 1 && sum.cells == 0 &&
           sum.pieces == 0);
    spong_ladder_destroy(ladder);
    spong_ladder_destroy(0);

    /* refused */
    options.skip = 0;
    options.max_cells = 0;
    ladder = (spong_ladder *)&options;
    assert(spong_ladder_create(&field, plan, trace, count, &options, &ladder) ==
           SPONG_EXACT_INVALID_ARGUMENT && ladder == 0);
    options.max_cells = 30;
    options.fan.order = 7;
    assert(spong_ladder_create(&field, plan, trace, count, &options, &ladder) ==
           SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_ladder_create(0, plan, trace, count, 0, &ladder) ==
           SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_ladder_create(&field, plan, 0, count, 0, &ladder) ==
           SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_ladder_advance(0, 1, &done) == SPONG_EXACT_INVALID_ARGUMENT);
    assert(spong_ladder_summarize(0, &sum) == SPONG_EXACT_INVALID_ARGUMENT);

    spong_fence_plan_destroy(plan);
    return 0;
}
