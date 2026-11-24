#include "spong/spong_fence.h"

#include <assert.h>
#include <math.h>
#include <string.h>

int main(void) {
    spong_fence_policy policy = {10, 0};
    spong_fence_sign sign;

    /* one polynomial on [0, 1] */
    const char *positive[] = {"1", "2", "3"};
    assert(spong_polynomial_sign_unit_decimal(
        positive, 0, 3, &policy, &sign) == SPONG_EXACT_OK);
    assert(sign.resolved == 1 && sign.sign == 1 && sign.degree == 2);
    assert(sign.pieces == 1 && sign.peak_coefficient_bits > 0);

    const char *touches[] = {"1", "-4", "4"};            /* (1 - 2x)^2 */
    assert(spong_polynomial_sign_unit_decimal(
        touches, 0, 3, &policy, &sign) == SPONG_EXACT_OK);
    assert(sign.resolved == 1 && sign.sign == 0);

    const char *shallow_num[] = {"1000001", "-4", "4"};   /* + 1e-6 */
    const char *shallow_den[] = {"1000000", "1", "1"};
    assert(spong_polynomial_sign_unit_decimal(
        shallow_num, shallow_den, 3, &policy, &sign) == SPONG_EXACT_OK);
    assert(sign.resolved == 1 && sign.sign == 1 && sign.pieces > 1);
    spong_fence_policy no_halving = {0, 0};
    assert(spong_polynomial_sign_unit_decimal(
        shallow_num, shallow_den, 3, &no_halving, &sign) == SPONG_EXACT_OK);
    assert(sign.resolved == 0);
    spong_fence_policy tight = {10, 8};
    assert(spong_polynomial_sign_unit_decimal(
        shallow_num, shallow_den, 3, &tight, &sign) == SPONG_EXACT_WORK_LIMIT);

    assert(spong_polynomial_sign_unit_decimal(
        0, 0, 0, &policy, &sign) == SPONG_EXACT_OK);
    assert(sign.resolved == 1 && sign.sign == 0);
    const char *garbage[] = {"1", "two"};
    assert(spong_polynomial_sign_unit_decimal(
        garbage, 0, 2, &policy, &sign) == SPONG_EXACT_PARSE_FAILURE);
    const char *zero_den[] = {"1", "0"};
    assert(spong_polynomial_sign_unit_decimal(
        positive, zero_den, 2, &policy, &sign) == SPONG_EXACT_INVALID_ARGUMENT);

    /* A = 1 + b^2, B = b, along a = 1, b = s:
       Fa = -2 (s^2 - s + 1) < 0,  Fb = 2 - 2 s >= 0, zero at s = 1 */
    const char *a[] = {"1", "0", "1"};
    const char *b[] = {"0", "1"};
    spong_fence_plan *plan = 0;
    assert(spong_fence_plan_create_decimal(
        a, 3, "1", b, 2, "1", &plan) == SPONG_EXACT_OK);
    assert(plan != 0);
    const char *pa[] = {"1"};
    const char *pb[] = {"0", "1"};
    spong_fence_query queries[6];
    memset(queries, 0, sizeof(queries));
    queries[0].form = SPONG_FENCE_CROSS;
    queries[1].form = SPONG_FENCE_DOT;
    queries[2].form = SPONG_FENCE_LINEAR;
    queries[2].w0_numerator = "1";
    queries[2].w1_numerator = "0";
    queries[3].form = SPONG_FENCE_LINEAR;
    queries[3].w0_numerator = "0";
    queries[3].w1_numerator = "1";
    queries[4].form = SPONG_FENCE_CONE;       /* Fa^2 - Fb^2 / 4 > 0 */
    queries[4].w0_numerator = "1";
    queries[4].w1_numerator = "0";
    queries[4].k_numerator = "1";
    queries[4].k_denominator = "4";
    queries[5].form = SPONG_FENCE_CONE;       /* Fb^2 - 2 Fa^2 < 0 */
    queries[5].w0_numerator = "0";
    queries[5].w1_numerator = "1";
    queries[5].k_numerator = "2";
    spong_fence_sign out[6];
    assert(spong_fence_plan_arc_signs_decimal(
        plan, pa, 0, 1, pb, 0, 2, queries, 6, &policy, out) == SPONG_EXACT_OK);
    const int expected[6] = {1, 0, -1, 0, 1, -1};
    for (int i = 0; i < 6; ++i) {
        assert(out[i].status == SPONG_EXACT_OK);
        assert(out[i].resolved == 1);
        assert(out[i].sign == expected[i]);
    }
    assert(out[0].degree == 2 && out[4].degree == 4);

    /* the same arc as Hermite data */
    const double p0[2] = {1.0, 0.0}, m0[2] = {0.0, 1.0};
    const double p1[2] = {1.0, 1.0}, m1[2] = {0.0, 1.0};
    spong_fence_sign cross, dot;
    assert(spong_fence_plan_hermite_signs(
        plan, p0, m0, p1, m1, &policy, &cross, &dot) == SPONG_EXACT_OK);
    assert(cross.resolved == 1 && cross.sign == 1);
    assert(dot.resolved == 1 && dot.sign == 0);
    const double bad[2] = {NAN, 0.0};
    assert(spong_fence_plan_hermite_signs(
        plan, bad, m0, p1, m1, &policy, &cross, &dot)
           == SPONG_EXACT_INVALID_ARGUMENT);

    /* an unknown form is refused, not guessed */
    queries[0].form = 17;
    assert(spong_fence_plan_arc_signs_decimal(
        plan, pa, 0, 1, pb, 0, 2, queries, 1, &policy, out)
           == SPONG_EXACT_INVALID_ARGUMENT);

    /* a launch block at the saddle (0, 0) of this model */
    spong_launch_block block = {
        {{-0.05133222260935266, -0.26311049649063895},
         {-0.21366777739064735, -0.16188950350936104},
         {0.05133222260935266, 0.26311049649063895},
         {0.21366777739064735, 0.16188950350936104}},
        {-0.85, 0.53}, 0.5, 0.25};
    spong_launch_policy launch_policy = {10, 6000, 0};
    spong_launch_verdict verdict;
    assert(spong_fence_plan_launch_block(
        plan, &block, "0", "1", "0", "1", &launch_policy, &verdict)
           == SPONG_EXACT_OK);
    assert(verdict.orientation == -1 && verdict.saddle_inside == 1);
    assert(verdict.side[0] == 1 && verdict.side[1] == 1);
    assert(verdict.exit[0] == 1 && verdict.exit[1] == 1);
    assert(verdict.cone == 1 && verdict.pieces == 1);
    assert(verdict.speed2_bound > 0.5 && verdict.speed2_bound < 2.0);
    /* a margin the Hessian cannot give: not shown, and reported as such */
    spong_launch_block greedy = block;
    greedy.c = 5.0;
    launch_policy.max_pieces = 200;
    assert(spong_fence_plan_launch_block(
        plan, &greedy, "0", "1", "0", "1", &launch_policy, &verdict)
           == SPONG_EXACT_OK);
    assert(verdict.exit[0] == 1 && verdict.cone == 0);
    assert(verdict.speed2_bound == 0.0);
    /* away from the saddle: evaluation stops at (C1) */
    spong_launch_block away = block;
    for (int j = 0; j < 4; ++j)
        away.corner[j][0] += 0.5;
    assert(spong_fence_plan_launch_block(
        plan, &away, "0", "1", "0", "1", &launch_policy, &verdict)
           == SPONG_EXACT_OK);
    assert(verdict.orientation == -1 && verdict.saddle_inside == 0);
    assert(verdict.exit[0] == 0 && verdict.cone == 0 && verdict.pieces == 0);
    /* corners out of order: not convex */
    spong_launch_block twisted = block;
    twisted.corner[1][0] = block.corner[2][0];
    twisted.corner[1][1] = block.corner[2][1];
    twisted.corner[2][0] = block.corner[1][0];
    twisted.corner[2][1] = block.corner[1][1];
    assert(spong_fence_plan_launch_block(
        plan, &twisted, "0", "1", "0", "1", &launch_policy, &verdict)
           == SPONG_EXACT_OK);
    assert(verdict.orientation == 0 && verdict.saddle_inside == 0);
    spong_launch_block flat = block;
    flat.kappa = 0.0;
    assert(spong_fence_plan_launch_block(
        plan, &flat, "0", "1", "0", "1", &launch_policy, &verdict)
           == SPONG_EXACT_INVALID_ARGUMENT);

    spong_fence_plan_destroy(plan);
    spong_fence_plan_destroy(0);

    assert(spong_fence_plan_create_decimal(
        a, 3, "0", b, 2, "1", &plan) == SPONG_EXACT_INVALID_ARGUMENT);
    assert(plan == 0);
    return 0;
}
