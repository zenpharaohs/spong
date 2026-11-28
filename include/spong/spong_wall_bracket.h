#ifndef SPONG_WALL_BRACKET_H
#define SPONG_WALL_BRACKET_H

#include "spong_smale.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    const spong_rational_input *alpha, *beta;
    size_t alpha_count, beta_count;
    spong_rational_input loss_constant;
    /* Exact root enclosures from the Morse inventory, B saddle then N saddle. */
    spong_rational_input saddle_b[2][2];
    spong_rational_input original[2], refined[2];
    /* Optional dyadic launch proposal controls. Zero selects the default. */
    unsigned int uniform_reach_shift, uniform_slope_margin_shift;
} spong_wall_bracket_input;

typedef struct {
    /* Endpoint, shot (unstable then stable), lower/upper rational string. */
    char *crossings[2][2][2];
    char *gaps[2][2];
    long state_derivative_upper[2], parameter_forcing_upper[2];
    const char *reason;  /* Static diagnostic if the checker refuses. */
} spong_wall_bracket_result;

/* Validate the two shots on each endpoint, uniform comparison bounds on the
 * original bracket, and the opposite crossing orders at b = 0. The input
 * polynomials use the common rheostat coordinate x = Lambda*a. The caller
 * supplies the positive-A Morse inventory and its two isolated roots.
 * Release the result after any call, including refusal. */
SPONG_API int spong_wall_bracket_check(const spong_wall_bracket_input *in,
                                      spong_wall_bracket_result *out);
SPONG_API void spong_wall_bracket_clear(spong_wall_bracket_result *out);

enum { SPONG_WALL_SHOT_COUNT = 4, SPONG_WALL_CELL_WIDTH = 23 };

typedef struct {
    int direction, root_up;
    char *saddle_a[2], *saddle_b[2], *slopes[2];
    char *reach, *launch_b, *launch_box[2], *section_box[2];
    /* Row-major, NUL-terminated decimal integers for each cell:
     * b, h, incoming radius, added radius, tube lower/upper, Taylor coefficients.
     * Each integer is in units of 2^-176 in the (x, direction*b) chart. */
    char *cells;
    size_t cell_count;
} spong_wall_shot_packet;

typedef struct {
    /* Lower endpoint followed by upper, unstable shot then stable at each. */
    spong_wall_shot_packet shots[SPONG_WALL_SHOT_COUNT];
    const char *reason;
} spong_wall_shot_result;

/* Propose the four packets for independent Isabelle replay. Release the
 * result after any call, including refusal. The loss constant is unused. */
SPONG_API int spong_wall_shot_propose(const spong_wall_bracket_input *in,
                                     spong_wall_shot_result *out);
/* The first two entries cover the original parameter interval. Bounds are
 * in the common x chart, with the refined parameters unused. */
SPONG_API int spong_wall_uniform_propose(const spong_wall_bracket_input *in,
                                        spong_wall_shot_result *out);
SPONG_API void spong_wall_shot_clear(spong_wall_shot_result *out);

#ifdef __cplusplus
}
#endif
#endif
