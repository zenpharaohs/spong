#ifndef SPONG_LADDER_H
#define SPONG_LADDER_H

/*
 * Proposals for the fences of a traced unstable branch.
 *
 * The integration fan: beside the orbit through a point, the orbits through
 * neighbouring points stay on the side they started on.  A carried
 * neighbour is not an orbit, so it supplies only the shape of a wall; the
 * exact tests of spong_fence.h decide whether the wall holds.  This module
 * makes the proposal and asks.
 *
 * Everything here is binary64 and decides nothing about the flow.  Its
 * arithmetic is fixed -- IEEE +, -, *, / and sqrt, each rounded once, no
 * fused multiply-add, lengths as sqrt(x*x + y*y) -- so that a proposal is
 * the same on every platform given the same stepper results.
 */

#include <stddef.h>
#include <stdint.h>

#include "spong_fence.h"
#include "spong_gauss2.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    int32_t order;            /* of the potential-rate stepper: 4, 6 or 8 */
    uint32_t max_depth;       /* halvings allowed in one exact test */
    uint32_t turn_depth;      /* a carry substep is cut into <= 2^turn_depth pieces */
    uint32_t max_nodes;       /* a wall of one cell with more nodes is given up */
    double tan_turn;          /* tangent of the angle the field may turn on one arc */
    double speed;             /* factor by which |F|^2 may change on one arc */
} spong_fan_policy;

/* order 6, depth 10, 2^7 pieces, 160 nodes, tan(0.1), 1.25 */
SPONG_API void spong_fan_policy_default(spong_fan_policy *policy);

typedef enum {
    SPONG_FAN_PROVED = 0,     /* both walls passed every exact test */
    SPONG_FAN_NO_CARRY = 1,   /* the stepper could not carry a wall at any refinement */
    SPONG_FAN_NO_TEST = 2     /* no refinement and opening angle passed */
} spong_fan_outcome;

typedef struct {
    int32_t status;           /* spong_exact_status of the exact tests */
    int32_t outcome;          /* spong_fan_outcome */
    uint32_t substeps;        /* PROVED: the carry refinement, 2, 8 or 32 */
    double eps;               /* PROVED: the opening angle */
    double end[2][2];         /* PROVED: (a, b) of the right and left wall at the level */
    double grown;             /* PROVED: how far the two ends were moved outward */
    uint32_t tests;           /* exact tests asked for */
    uint32_t arcs[2];         /* PROVED: arcs of the right and of the left wall */
} spong_fan_cell;

/*
 * One fan cell: from the wall vertices right and left down to the loss level.
 *
 * Each wall vertex is carried to the level by spong_potential_step in 2, 8 or
 * 32 substeps, a substep being halved where the field turns by more than the
 * policy's angle across it or |F|^2 changes by more than its factor.  The
 * wall is that path opened outward by an angle eps: node j is moved outward
 * by eps times the length so far, and its tangent is the unit field direction
 * plus eps times the outward normal.  Consecutive nodes are joined by cubic
 * Hermite arcs.  Along every arc p' x F must have the wall's sign (+ on the
 * right, - on the left) and p' . F must be positive; both are asked of the
 * plan.  Angles 1e-8, 1e-7, 1e-6 are tried at every refinement before
 * 1e-5 ... 1e-2 are tried at any, and the first combination that passes on
 * both walls is returned.
 *
 * field.C must be the model's constant.  arc_data, when not NULL, receives
 * eight doubles per accepted arc (p0, m0, p1, m1), the right wall's arcs
 * first, as far as arc_capacity doubles allow.  Returns a spong_exact_status.
 */
SPONG_API int spong_fan_cell_propose(
    const spong_field *field,
    const spong_fence_plan *plan,
    const double right[2], const double left[2],
    double level,
    const spong_fan_policy *policy,
    double *arc_data, size_t arc_capacity,
    spong_fan_cell *out);

/* ------------------------------------------------------------------ */
/* the graph chart                                                      */
/* ------------------------------------------------------------------ */

/*
 * One graph cell between the trace vertices v0 and v1 (see
 * spong_fence_plan_graph_cell, which does the rational construction and
 * the tests).  This function supplies the binary64 part, the slopes dy/dx
 * proposed at the two vertices:
 *
 *   the field's own slope Fy/Fx there, and
 *   the slope of the curve the branch is slaved to: the backbone a = B/A
 *   in chart 1, (B'A - BA')/A^2, and the b-nullcline a = 2B'/A' in chart 0,
 *   the reciprocal of 2 (B''A' - B'A'')/A'^2.
 *
 * A, A', A'', B, B', B'' are Horner sums of the field's coefficient arrays
 * in the fixed arithmetic of this module.  A proposal is used when both of
 * its slopes are finite.  points (four doubles: a, b of the first point,
 * a, b of the second) is read for the WINDOW and EDGE entries, scale for
 * FRESH, *width for CONTINUE; on a proved cell *width holds the exit
 * half-width and *record, when record is not NULL, what defines the cell.
 * Returns a spong_exact_status.
 */
SPONG_API int spong_graph_cell_propose(
    const spong_field *field,
    const spong_fence_plan *plan,
    const double v0[2], const double v1[2],
    int32_t chart,
    int32_t entry,
    const double *points,
    double scale,
    spong_fence_width *width,
    uint32_t max_depth,
    spong_graph_record *record,
    spong_graph_cell *out);

/* ------------------------------------------------------------------ */
/* the ladder                                                           */
/* ------------------------------------------------------------------ */

/*
 * A ladder of cells along a traced branch, each cell proved or the ladder
 * broken there.  The trace is a list of points (a, b) in the order of the
 * flow.  The vertices of the ladder are the trace vertices skip,
 * skip + stride, ... short of the last `tail`, stride chosen for about
 * max_cells cells, keeping a vertex only when its loss is below the last
 * kept one by more than 1e-13 (1 + |loss|).  Cell k runs from the level of
 * vertex k to the level of vertex k + 1.
 *
 * In each cell, in this order:
 *   1. a fan cell from the current walls (or from a seed around the trace:
 *      the vertex moved by gap times a transverse length to either side),
 *      unless the previous cell was a graph cell;
 *   2. a graph cell: continuing the previous one, or taking the fan's
 *      window across (first in a cell that starts one vertex back, so that
 *      the window lies over it), or, where there is nothing to continue,
 *      started afresh.  A graph cell that fails between two ladder vertices
 *      is tried in halves at the trace vertices between them, to depth 8;
 *   3. where a continued graph cell fails, a fan cell from its exit points.
 * When all fail the ladder breaks: the cell is recorded and the next cell
 * starts from a new seed.  A run is a maximal sequence of proved cells.
 */
typedef struct {
    uint32_t skip;            /* trace vertices left out at the start */
    uint32_t tail;            /* and at the end */
    uint32_t max_cells;       /* the stretch is subsampled to about this many */
    double gap;               /* seed half-width over the transverse length */
    int32_t has_walls;        /* start from wall[], not from a seed: the exit */
    double wall[2][2];        /*   window of a launch block, right then left */
    spong_fan_policy fan;
} spong_ladder_options;

/* skip 600, tail 40, 200 cells, gap 0.3, no walls, the default fan policy */
SPONG_API void spong_ladder_options_default(spong_ladder_options *options);

typedef struct spong_ladder spong_ladder;

typedef enum {
    SPONG_LADDER_BREAK_CARRY = 1,   /* fan: the stepper could not carry a wall */
    SPONG_LADDER_BREAK_TEST = 2,    /* fan: no refinement and angle passed */
    SPONG_LADDER_BREAK_GRAPH = 3    /* the graph chart could not be continued */
} spong_ladder_break_reason;

typedef struct {
    uint32_t cell;            /* index of the cell that was not proved */
    int32_t reason;           /* spong_ladder_break_reason */
    int32_t chart;            /* chart the cell would have had: 0 or 1 */
    double a, b;              /* its first vertex */
} spong_ladder_break;

typedef struct {
    uint32_t first, last;     /* cells of the run */
    uint32_t cells, fan, graph;
    double max_eps;           /* largest opening angle of its fan cells */
    double widening;          /* total outward growth of its fan cells */
    double length;            /* chord length of the trace along it */
    double entry_gap;         /* width of the window at its top */
    double exit_gap;          /* and at its bottom */
    double top_level, bottom_level;
    double exit[2][2];        /* (a, b) of the right and left exit points */
} spong_ladder_run;

typedef struct {
    int32_t status;           /* spong_exact_status of the last advance */
    int32_t too_short;        /* fewer than 8 trace vertices in the stretch */
    int32_t done;             /* every cell has been attempted */
    int32_t first_cell;       /* how wall[] was left: 0 not, 1 fan, 2 graph */
    uint32_t vertices;        /* of the ladder */
    uint32_t cells;           /* attempted so far */
    uint32_t proved, fan_cells, graph_cells;
    uint32_t handoffs;        /* changes of chart inside runs */
    uint32_t collapse_cells;  /* fan cells whose window more than halved */
    uint32_t runs, breaks;
    uint32_t pieces;          /* accepted so far (spong_ladder_get_piece) */
    uint32_t eps_count[7];    /* fan cells by angle 1e-8 ... 1e-2 */
    uint32_t inside, seen;    /* cell exits with the trace vertex between them */
    uint64_t tests;           /* exact tests asked for */
    double top_level, bottom_level;   /* of the first and the last vertex */
    double arclength;         /* chord length through the ladder's vertices */
    double widening;          /* summed over the runs, in their order */
    double longest_run;       /* largest run length */
    uint32_t boxes;           /* fan pieces with a box */
    uint32_t box_same;        /* of them, tied to the piece before in its chart */
    uint32_t box_flips;       /* and tied to it across a change of chart */
    uint64_t box_tests;       /* exact tests asked for the boxes */
    uint32_t straight;        /* fan pieces proved with straight rungs */
    uint64_t straight_tests;  /* exact tests asked for that */
} spong_ladder_summary;

/*
 * A ladder over trace (count points, 2 count doubles, copied).  field and
 * plan are borrowed and must outlive the ladder; field.C must be the
 * model's constant.  Returns a spong_exact_status.
 */
SPONG_API int spong_ladder_create(
    const spong_field *field,
    const spong_fence_plan *plan,
    const double *trace, size_t count,
    const spong_ladder_options *options,
    spong_ladder **ladder);

SPONG_API void spong_ladder_destroy(spong_ladder *ladder);

/*
 * Attempt up to `cells` more cells.  *done (may be NULL) is set when none
 * remain.  The budget of time is the caller's: advance a cell at a time and
 * stop when it is spent.  Returns a spong_exact_status; after a failure the
 * ladder does not advance further.
 */
SPONG_API int spong_ladder_advance(spong_ladder *ladder, uint32_t cells,
                                   int32_t *done);

/* The record so far.  A run still open counts, closed at its last cell. */
SPONG_API int spong_ladder_summarize(const spong_ladder *ladder,
                                     spong_ladder_summary *out);
SPONG_API int spong_ladder_get_run(const spong_ladder *ladder, uint32_t index,
                                   spong_ladder_run *out);
SPONG_API int spong_ladder_get_break(const spong_ladder *ladder, uint32_t index,
                                     spong_ladder_break *out);

/* ------------------------------------------------------------------ */
/* what a ladder accepted                                               */
/* ------------------------------------------------------------------ */

/*
 * The pieces of the proved cells, in the order of the flow: what an
 * independent checker needs to form the tested curves again and to repeat
 * the exact tests, and nothing of how they were found.  A proved cell is
 * one fan piece, or one or more graph pieces (a graph cell cut at trace
 * vertices).  A cell that was not proved leaves no piece.
 *
 * A fan piece is two walls of cubic Hermite arcs, eight doubles each,
 * (p0, m0, p1, m1) with p and m pairs (a, b):
 *
 *     p(s) = p0 + m0 s + (3 (p1 - p0) - 2 m0 - m1) s^2
 *               + (2 (p0 - p1) + m0 + m1) s^3,      s in [0, 1].
 *
 * Along every arc of the right wall p' x F > 0, along every arc of the
 * left wall p' x F < 0, and along both p' . F > 0.  Consecutive arcs of a
 * wall share their end point; the first starts at start[], the last ends
 * at end[].  A wall without arcs is its start vertex, which was already at
 * the level.
 *
 * A graph piece is the cell |y - h(x)| <= e(x) of spong_fence.h between
 * its vertices v0 and v1, in its chart (0: x = a, y = b; 1: x = b, y = a).
 * With t = (x - x0)/(x1 - x0), h is the cubic Hermite interpolant of y
 * through the two vertices with the slopes dy/dx given, the cell runs over
 * t in [t_in, 1], and e is linear in t from e_in at t_in to e_out at 1.
 * The three rationals are decimal texts in lowest terms, numerator then
 * denominator.  p' x F has the strict sign of a fence along y = h + e and
 * along y = h - e, and of a rung crossed forward at both ends; for an EDGE
 * entry the segment from point[0] to point[1] lies strictly between the
 * fences.
 *
 * origin says what a piece starts from:
 *
 *   SEED   nothing before it: a seed around the trace vertex (fan) or a
 *          fresh window (graph).  A run begins here.
 *   WALLS  the wall vertices given to the ladder: start[] of a fan piece,
 *          point[] of a graph piece entered through that edge.
 *   FAN    the ends of the fan piece before it: start[] of a fan piece;
 *          point[] (right, left) of a graph piece, which takes them as a
 *          window and may begin one vertex of the ladder back.
 *   GRAPH  the exit of the graph piece before it: continued in the same
 *          chart (v0 is its v1 and e_in its e_out, exactly); taken as a
 *          window in the other chart (point[] is its upper, lower); or
 *          handed to a fan piece (start[] is its exit points as right and
 *          left).
 *
 * Nothing but the tests named above has been made.  In particular a window
 * (entry WINDOW, and a fan piece of origin GRAPH) is placed in binary64:
 * that join is not an exact statement.
 */
typedef enum {
    SPONG_PIECE_FAN = 1,
    SPONG_PIECE_GRAPH = 2
} spong_ladder_piece_kind;

typedef enum {
    SPONG_ORIGIN_SEED = 0,
    SPONG_ORIGIN_WALLS = 1,
    SPONG_ORIGIN_FAN = 2,
    SPONG_ORIGIN_GRAPH = 3
} spong_ladder_piece_origin;

/*
 * The box of a fan piece (spong_fence_plan_box) and how it ties the piece to
 * the fan piece before it, for the checker in isabelle/Certificate.thy:
 *
 *   SAME  the box is in the chart and with the sign of the box before, and
 *         also holds the last arc of each wall of the piece before; it
 *         serves from the higher of the two levels at which this piece
 *         starts.
 *   FLIP  the same in the other chart; the lateral component of the box
 *         before has the sign of this box, and the two boxes overlap along
 *         the new travel coordinate.  box_lead names the wall whose start is
 *         the lower: there the run in the new chart begins with the last arc
 *         of the piece before.
 *   NONE  the box holds this piece alone and serves from the lower of its
 *         two start levels: a run begins.
 *
 * Every box serves down to the higher of the two levels at which the piece
 * ends.  The margins tried are a quarter of the lateral extent of the arcs
 * (plus 1/64 of the travel extent) and 1/16, 1/4, 1, 4 of the travel extent.
 */
typedef enum {
    SPONG_BOX_NONE = 0,
    SPONG_BOX_SAME = 1,
    SPONG_BOX_FLIP = 2
} spong_ladder_box_tie;

typedef struct {
    int32_t kind;             /* spong_ladder_piece_kind */
    int32_t origin;           /* spong_ladder_piece_origin */
    uint32_t cell;            /* the cell of the ladder it belongs to */
    /* a fan piece */
    double level;             /* the loss level its walls were carried to */
    double start[2][2];       /* (a, b) where the right and left wall start */
    double end[2][2];         /* and where they end */
    double eps;               /* the opening angle */
    uint32_t substeps;        /* the carry refinement */
    uint32_t arcs[2];         /* arcs of the right and of the left wall */
    const double *arc;        /* 8 (arcs[0] + arcs[1]) doubles, right first */
    int32_t box_lateral;      /* -1: no box; 0: lateral a, travel b; 1: lateral b, travel a */
    int32_t box_sign;         /* of the travel component of F on the box */
    int32_t box_other;        /* of the lateral component; 0: it has none */
    int32_t box_tie;          /* spong_ladder_box_tie */
    int32_t box_lead;         /* FLIP: 0 neither wall, 1 the right, 2 the left */
    double box_lo[2], box_hi[2];   /* a in [lo[0], hi[0]], b in [lo[1], hi[1]] */
    /* the fan piece read with straight rungs (spong_fence_plan_straight):
       the chart in which the piece, as a run by itself, is proved.  Tried:
       the chart of the fan piece before, the chart of the box, then the
       other. */
    int32_t straight_lateral; /* -1: none; 0: lateral a, travel b; 1: lateral b, travel a */
    int32_t straight_sign;    /* direction of travel along its arcs */
    /* either kind: no critical point in the piece (spong_fence_plan_free) */
    int32_t free;             /* B N keeps one sign on [free_b[0], free_b[1]] */
    double free_b[2];         /* an interval of b that holds the piece */
    /* a graph piece */
    int32_t chart;            /* 0: x = a, y = b;  1: x = b, y = a */
    int32_t entry;            /* spong_graph_entry */
    int32_t extended;         /* t_in is not zero */
    double v0[2], v1[2];      /* (a, b) of its two vertices */
    double slope[2];          /* dy/dx of h at v0 and at v1 */
    double point[2][2];       /* WINDOW, EDGE: (a, b) of the two points */
    double upper[2], lower[2];   /* its exit points, the nearest doubles */
    const char *t_in[2];      /* numerator, denominator */
    const char *e_in[2];
    const char *e_out[2];
} spong_ladder_piece;

/*
 * Piece `index` of those accepted so far (spong_ladder_summary.pieces).
 * The arcs and texts it points to belong to the ladder and stay valid
 * until the ladder is destroyed.
 */
SPONG_API int spong_ladder_get_piece(const spong_ladder *ladder, uint32_t index,
                                     spong_ladder_piece *out);

#ifdef __cplusplus
}
#endif

#endif
