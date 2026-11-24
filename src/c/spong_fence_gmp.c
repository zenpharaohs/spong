#include "spong/spong_fence.h"

#include <gmp.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

/* ------------------------------------------------------------------ */
/* integer polynomials, ascending, fixed capacity                      */
/* ------------------------------------------------------------------ */

typedef struct {
    mpz_t *c;
    size_t n;      /* coefficients in use; 0 is the zero polynomial */
    size_t cap;
} zpoly;

static int zp_init(zpoly *p, size_t cap) {
    p->c = NULL;
    p->n = 0;
    p->cap = 0;
    if (cap == 0)
        cap = 1;
    p->c = (mpz_t *)malloc(cap * sizeof(mpz_t));
    if (p->c == NULL)
        return -1;
    for (size_t i = 0; i < cap; ++i)
        mpz_init(p->c[i]);
    p->cap = cap;
    return 0;
}

static void zp_clear(zpoly *p) {
    if (p->c != NULL) {
        for (size_t i = 0; i < p->cap; ++i)
            mpz_clear(p->c[i]);
        free(p->c);
    }
    p->c = NULL;
    p->n = 0;
    p->cap = 0;
}

static void zp_trim(zpoly *p) {
    while (p->n > 0 && mpz_sgn(p->c[p->n - 1]) == 0)
        --p->n;
}

/* Extend with zeros to at least n coefficients. */
static int zp_grow(zpoly *p, size_t n) {
    if (n > p->cap)
        return -1;
    for (size_t i = p->n; i < n; ++i)
        mpz_set_ui(p->c[i], 0);
    if (n > p->n)
        p->n = n;
    return 0;
}

static int zp_copy(zpoly *r, const zpoly *a) {
    if (a->n > r->cap)
        return -1;
    for (size_t i = 0; i < a->n; ++i)
        mpz_set(r->c[i], a->c[i]);
    r->n = a->n;
    return 0;
}

/* r = a b; r is neither a nor b. */
static int zp_mul(zpoly *r, const zpoly *a, const zpoly *b) {
    if (a->n == 0 || b->n == 0) {
        r->n = 0;
        return 0;
    }
    size_t n = a->n + b->n - 1;
    if (n > r->cap)
        return -1;
    for (size_t i = 0; i < n; ++i)
        mpz_set_ui(r->c[i], 0);
    for (size_t i = 0; i < a->n; ++i) {
        if (mpz_sgn(a->c[i]) == 0)
            continue;
        for (size_t j = 0; j < b->n; ++j)
            mpz_addmul(r->c[i + j], a->c[i], b->c[j]);
    }
    r->n = n;
    return 0;
}

static int zp_deriv(zpoly *r, const zpoly *a) {
    if (a->n <= 1) {
        r->n = 0;
        return 0;
    }
    if (a->n - 1 > r->cap)
        return -1;
    for (size_t i = 1; i < a->n; ++i)
        mpz_mul_ui(r->c[i - 1], a->c[i], (unsigned long)i);
    r->n = a->n - 1;
    return 0;
}

/* r += s a */
static int zp_addmul(zpoly *r, const zpoly *a, mpz_srcptr s) {
    if (zp_grow(r, a->n) != 0)
        return -1;
    for (size_t i = 0; i < a->n; ++i)
        mpz_addmul(r->c[i], a->c[i], s);
    return 0;
}

/* r -= s a */
static int zp_submul(zpoly *r, const zpoly *a, mpz_srcptr s) {
    if (zp_grow(r, a->n) != 0)
        return -1;
    for (size_t i = 0; i < a->n; ++i)
        mpz_submul(r->c[i], a->c[i], s);
    return 0;
}

static int zp_add(zpoly *r, const zpoly *a) {
    if (zp_grow(r, a->n) != 0)
        return -1;
    for (size_t i = 0; i < a->n; ++i)
        mpz_add(r->c[i], r->c[i], a->c[i]);
    return 0;
}

static int zp_sub(zpoly *r, const zpoly *a) {
    if (zp_grow(r, a->n) != 0)
        return -1;
    for (size_t i = 0; i < a->n; ++i)
        mpz_sub(r->c[i], r->c[i], a->c[i]);
    return 0;
}

/*
 * r = sum_k g_k inner^k d^(deg g - k), by Horner; dpow[j] = d^j.  With
 * inner = d p for a rational polynomial p this is d^(deg g) g(p).
 */
static int zp_compose(zpoly *r, const zpoly *g, const zpoly *inner,
                      mpz_t *dpow, zpoly *tmp, mpz_t t) {
    if (g->n == 0) {
        r->n = 0;
        return 0;
    }
    size_t deg = g->n - 1;
    if (r->cap < 1)
        return -1;
    mpz_set(r->c[0], g->c[deg]);
    r->n = 1;
    for (size_t k = deg; k-- > 0;) {
        if (zp_mul(tmp, r, inner) != 0 || zp_copy(r, tmp) != 0)
            return -1;
        if (zp_grow(r, 1) != 0)
            return -1;
        mpz_mul(t, g->c[k], dpow[deg - k]);
        mpz_add(r->c[0], r->c[0], t);
    }
    return 0;
}

/* ------------------------------------------------------------------ */
/* the sign of an integer polynomial on [0, 1]                         */
/* ------------------------------------------------------------------ */

enum { WALK_SIGNED = 0, WALK_ZERO = 1, WALK_UNRESOLVED = 2 };

typedef struct {
    uint32_t max_depth;
    uint64_t max_bits;
    int sign;                /* the strict sign of the pieces decided so far */
    int final;               /* WALK_* */
    uint32_t pieces;
    uint64_t peak_bits;
    int32_t status;
} walk;

static uint64_t peak_bits_of(mpz_t *b, size_t count, uint64_t peak) {
    for (size_t i = 0; i < count; ++i) {
        if (mpz_sgn(b[i]) != 0) {
            uint64_t bits = (uint64_t)mpz_sizeinbase(b[i], 2);
            if (bits > peak)
                peak = bits;
        }
    }
    return peak;
}

/* +1 all positive, -1 all negative, 0 otherwise. */
static int pattern(mpz_t *b, size_t count) {
    int pos = 1, neg = 1;
    for (size_t i = 0; i < count; ++i) {
        int s = mpz_sgn(b[i]);
        if (s <= 0)
            pos = 0;
        if (s >= 0)
            neg = 0;
        if (!pos && !neg)
            return 0;
    }
    return pos ? 1 : -1;
}

/*
 * One Bernstein piece, b[0..n] on a common positive scale.  Returns 0 to go
 * on, 1 when the answer is final, -1 on failure.  The order (this piece, then
 * its right half, then its left half) is part of the contract: it fixes which
 * of "no strict sign" and "unresolved" is reported when both occur.
 */
static int walk_piece(walk *st, mpz_t *b, size_t n, uint32_t depth) {
    ++st->pieces;
    int s = pattern(b, n + 1);
    if (s != 0) {
        if (st->sign != 0 && s != st->sign) {
            st->final = WALK_ZERO;
            return 1;
        }
        st->sign = s;
        return 0;
    }
    int s0 = mpz_sgn(b[0]), s1 = mpz_sgn(b[n]);
    if (s0 == 0 || s1 == 0 || s0 != s1) {
        st->final = WALK_ZERO;
        return 1;
    }
    if (depth >= st->max_depth) {
        st->final = WALK_UNRESOLVED;
        return 1;
    }
    /* de Casteljau at 1/2 without the halvings: both halves come out on
       the scale 2^n. */
    mpz_t *work = (mpz_t *)malloc(3 * (n + 1) * sizeof(mpz_t));
    if (work == NULL) {
        st->status = SPONG_EXACT_ALLOCATION_FAILURE;
        return -1;
    }
    mpz_t *left = work, *right = work + (n + 1), *row = work + 2 * (n + 1);
    for (size_t i = 0; i < 3 * (n + 1); ++i)
        mpz_init(work[i]);
    for (size_t i = 0; i <= n; ++i)
        mpz_set(row[i], b[i]);
    mpz_mul_2exp(left[0], row[0], (mp_bitcnt_t)n);
    mpz_mul_2exp(right[n], row[n], (mp_bitcnt_t)n);
    for (size_t r = 1; r <= n; ++r) {
        for (size_t i = 0; i + r <= n; ++i)
            mpz_add(row[i], row[i], row[i + 1]);
        mpz_mul_2exp(left[r], row[0], (mp_bitcnt_t)(n - r));
        mpz_mul_2exp(right[n - r], row[n - r], (mp_bitcnt_t)(n - r));
    }
    st->peak_bits = peak_bits_of(left, n + 1, st->peak_bits);
    st->peak_bits = peak_bits_of(right, n + 1, st->peak_bits);
    int result;
    if (st->max_bits != 0 && st->peak_bits > st->max_bits) {
        st->status = SPONG_EXACT_WORK_LIMIT;
        result = -1;
    } else {
        result = walk_piece(st, right, n, depth + 1);
        if (result == 0)
            result = walk_piece(st, left, n, depth + 1);
    }
    for (size_t i = 0; i < 3 * (n + 1); ++i)
        mpz_clear(work[i]);
    free(work);
    return result;
}

/*
 * Bernstein coefficients times binomials, beta_i = C(n, i) b_i, of the
 * polynomial c of degree n = c->n - 1 >= 0: the coefficients of
 * (1 + x)^n c(x / (1 + x)), i.e. the reversal of the Taylor shift by one of
 * the reversal of c.  Additions only.  beta has n + 1 initialised entries.
 */
static void beta_from_power(mpz_t *beta, const zpoly *c) {
    size_t n = c->n - 1;
    for (size_t i = 0; i <= n; ++i)
        mpz_set(beta[i], c->c[n - i]);
    for (size_t i = 0; i < n; ++i)
        for (size_t j = n; j-- > i;)
            mpz_add(beta[j], beta[j], beta[j + 1]);
    for (size_t i = 0, j = n; i < j; ++i, --j)
        mpz_swap(beta[i], beta[j]);
}

static void sign_clear(spong_fence_sign *out) {
    out->status = SPONG_EXACT_OK;
    out->sign = 0;
    out->resolved = 1;
    out->degree = 0;
    out->pieces = 0;
    out->peak_coefficient_bits = 0;
}

/* Sign on [0, 1] of the integer polynomial c, which is trimmed in place. */
static int sign_unit(zpoly *c, const spong_fence_policy *policy,
                     spong_fence_sign *out) {
    uint32_t max_depth = policy != NULL ? policy->max_depth : 10;
    uint64_t max_bits = policy != NULL ? policy->max_coefficient_bits : 0;
    sign_clear(out);
    zp_trim(c);
    if (c->n == 0)
        return SPONG_EXACT_OK;              /* the zero polynomial: sign 0 */
    size_t n = c->n - 1;
    out->degree = (uint32_t)n;
    out->peak_coefficient_bits = peak_bits_of(c->c, n + 1, 0);
    if (max_bits != 0 && out->peak_coefficient_bits > max_bits) {
        out->status = SPONG_EXACT_WORK_LIMIT;
        return out->status;
    }
    mpz_t *beta = (mpz_t *)malloc((n + 1) * sizeof(mpz_t));
    if (beta == NULL) {
        out->status = SPONG_EXACT_ALLOCATION_FAILURE;
        return out->status;
    }
    for (size_t i = 0; i <= n; ++i)
        mpz_init(beta[i]);
    beta_from_power(beta, c);
    out->peak_coefficient_bits =
        peak_bits_of(beta, n + 1, out->peak_coefficient_bits);
    out->pieces = 1;
    int s = pattern(beta, n + 1);
    if (s != 0) {
        out->sign = s;
    } else {
        int s0 = mpz_sgn(beta[0]), s1 = mpz_sgn(beta[n]);
        if (s0 == 0 || s1 == 0 || s0 != s1) {
            out->sign = 0;
        } else if (max_depth == 0) {
            out->resolved = 0;
        } else {
            /* b_i n! = beta_i i! (n - i)!: one common scale for the halving. */
            mpz_t f;
            mpz_init(f);
            mpz_fac_ui(f, (unsigned long)n);
            for (size_t i = 0; i <= n; ++i) {
                mpz_mul(beta[i], beta[i], f);
                if (i < n) {
                    mpz_mul_ui(f, f, (unsigned long)(i + 1));
                    mpz_divexact_ui(f, f, (unsigned long)(n - i));
                }
            }
            mpz_clear(f);
            walk st;
            st.max_depth = max_depth;
            st.max_bits = max_bits;
            st.sign = 0;
            st.final = WALK_SIGNED;
            st.pieces = 0;
            st.peak_bits = peak_bits_of(beta, n + 1, out->peak_coefficient_bits);
            st.status = SPONG_EXACT_OK;
            int r = walk_piece(&st, beta, n, 0);
            out->pieces = st.pieces;
            out->peak_coefficient_bits = st.peak_bits;
            if (r < 0) {
                out->status = st.status;
            } else if (st.final == WALK_UNRESOLVED) {
                out->resolved = 0;
            } else if (st.final == WALK_ZERO) {
                out->sign = 0;
            } else {
                out->sign = st.sign;
            }
        }
    }
    for (size_t i = 0; i <= n; ++i)
        mpz_clear(beta[i]);
    free(beta);
    return out->status;
}

/* ------------------------------------------------------------------ */
/* decimal input                                                       */
/* ------------------------------------------------------------------ */

static int parse_integer(mpz_t z, const char *text) {
    if (text == NULL || text[0] == '\0')
        return SPONG_EXACT_PARSE_FAILURE;
    return mpz_set_str(z, text, 10) == 0 ? SPONG_EXACT_OK
                                         : SPONG_EXACT_PARSE_FAILURE;
}

/* A positive denominator; NULL means 1. */
static int parse_denominator(mpz_t z, const char *text) {
    if (text == NULL) {
        mpz_set_ui(z, 1);
        return SPONG_EXACT_OK;
    }
    int status = parse_integer(z, text);
    if (status != SPONG_EXACT_OK)
        return status;
    return mpz_sgn(z) > 0 ? SPONG_EXACT_OK : SPONG_EXACT_INVALID_ARGUMENT;
}

/* Numerators and positive denominators (denominators may be NULL: all 1). */
static int parse_rationals(mpz_t *num, mpz_t *den, size_t count,
                           const char *const *numerators,
                           const char *const *denominators) {
    for (size_t i = 0; i < count; ++i) {
        int status = parse_integer(num[i], numerators[i]);
        if (status != SPONG_EXACT_OK)
            return status;
        status = parse_denominator(
            den[i], denominators != NULL ? denominators[i] : NULL);
        if (status != SPONG_EXACT_OK)
            return status;
    }
    return SPONG_EXACT_OK;
}

static mpz_t *z_array(size_t count) {
    mpz_t *z = (mpz_t *)malloc((count ? count : 1) * sizeof(mpz_t));
    if (z == NULL)
        return NULL;
    for (size_t i = 0; i < count; ++i)
        mpz_init(z[i]);
    return z;
}

static void z_array_free(mpz_t *z, size_t count) {
    if (z == NULL)
        return;
    for (size_t i = 0; i < count; ++i)
        mpz_clear(z[i]);
    free(z);
}

int spong_polynomial_sign_unit_decimal(
        const char *const *numerators, const char *const *denominators,
        size_t count, const spong_fence_policy *policy,
        spong_fence_sign *out) {
    if (out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    sign_clear(out);
    if (count == 0)
        return SPONG_EXACT_OK;
    if (numerators == NULL) {
        out->status = SPONG_EXACT_INVALID_ARGUMENT;
        return out->status;
    }
    zpoly c;
    mpz_t *den = z_array(count);
    if (den == NULL || zp_init(&c, count) != 0) {
        z_array_free(den, count);
        out->status = SPONG_EXACT_ALLOCATION_FAILURE;
        return out->status;
    }
    int status = parse_rationals(c.c, den, count, numerators, denominators);
    if (status == SPONG_EXACT_OK) {
        mpz_t lcm, t;
        mpz_init_set_ui(lcm, 1);
        mpz_init(t);
        for (size_t i = 0; i < count; ++i)
            mpz_lcm(lcm, lcm, den[i]);
        for (size_t i = 0; i < count; ++i) {
            mpz_divexact(t, lcm, den[i]);
            mpz_mul(c.c[i], c.c[i], t);
        }
        mpz_clears(lcm, t, (mpz_ptr)NULL);
        c.n = count;
        status = sign_unit(&c, policy, out);
    }
    out->status = status;
    zp_clear(&c);
    z_array_free(den, count);
    return status;
}

/* ------------------------------------------------------------------ */
/* the plan                                                            */
/* ------------------------------------------------------------------ */

struct spong_fence_plan {
    zpoly a, b, da, db;      /* integer numerators of A, B, A', B' */
    zpoly dda, ddb;          /* and of A'', B'' */
    mpz_t den_a, den_b;      /* positive denominators */
    size_t deg_a, deg_b;     /* 0 for constants and for zero */
};

void spong_fence_plan_destroy(spong_fence_plan *plan) {
    if (plan == NULL)
        return;
    zp_clear(&plan->a);
    zp_clear(&plan->b);
    zp_clear(&plan->da);
    zp_clear(&plan->db);
    zp_clear(&plan->dda);
    zp_clear(&plan->ddb);
    mpz_clears(plan->den_a, plan->den_b, (mpz_ptr)NULL);
    free(plan);
}

static int plan_side(zpoly *p, zpoly *dp, zpoly *ddp, mpz_t den, size_t *deg,
                     const char *const *numerators, size_t count,
                     const char *denominator) {
    if (zp_init(p, count) != 0 || zp_init(dp, count) != 0 ||
        zp_init(ddp, count) != 0)
        return SPONG_EXACT_ALLOCATION_FAILURE;
    for (size_t i = 0; i < count; ++i) {
        int status = parse_integer(p->c[i], numerators[i]);
        if (status != SPONG_EXACT_OK)
            return status;
    }
    p->n = count;
    zp_trim(p);
    int status = parse_denominator(den, denominator);
    if (status != SPONG_EXACT_OK)
        return status;
    if (zp_deriv(dp, p) != 0 || zp_deriv(ddp, dp) != 0)
        return SPONG_EXACT_INTERNAL_FAILURE;
    *deg = p->n > 0 ? p->n - 1 : 0;
    return SPONG_EXACT_OK;
}

int spong_fence_plan_create_decimal(
        const char *const *a_numerators, size_t a_count,
        const char *a_denominator,
        const char *const *b_numerators, size_t b_count,
        const char *b_denominator,
        spong_fence_plan **plan_out) {
    if (plan_out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    *plan_out = NULL;
    if (a_numerators == NULL || b_numerators == NULL || a_count == 0 ||
        b_count == 0)
        return SPONG_EXACT_INVALID_ARGUMENT;
    spong_fence_plan *plan =
        (spong_fence_plan *)calloc(1, sizeof(spong_fence_plan));
    if (plan == NULL)
        return SPONG_EXACT_ALLOCATION_FAILURE;
    mpz_inits(plan->den_a, plan->den_b, (mpz_ptr)NULL);
    int status = plan_side(&plan->a, &plan->da, &plan->dda, plan->den_a,
                           &plan->deg_a, a_numerators, a_count, a_denominator);
    if (status == SPONG_EXACT_OK)
        status = plan_side(&plan->b, &plan->db, &plan->ddb, plan->den_b,
                           &plan->deg_b, b_numerators, b_count, b_denominator);
    if (status != SPONG_EXACT_OK) {
        spong_fence_plan_destroy(plan);
        return status;
    }
    *plan_out = plan;
    return SPONG_EXACT_OK;
}

/* ------------------------------------------------------------------ */
/* the field along an arc                                              */
/* ------------------------------------------------------------------ */

typedef struct {
    zpoly pa, pb;            /* d pa, d pb with d the arc's denominator */
    zpoly dpa, dpb;          /* their derivatives in s */
    zpoly at, bt, apt, bpt;  /* A, B, A', B' composed with pb, scaled */
    zpoly fa, fb;            /* Fa, Fb along the arc times one positive factor */
    zpoly u, v, w, form, tmp;
    mpz_t *dpow;
    size_t dpow_count;
    mpz_t d, c1, c2, t;
    int live;
} arc_work;

static void arc_clear(arc_work *w) {
    if (!w->live)
        return;
    zp_clear(&w->pa); zp_clear(&w->pb); zp_clear(&w->dpa); zp_clear(&w->dpb);
    zp_clear(&w->at); zp_clear(&w->bt); zp_clear(&w->apt); zp_clear(&w->bpt);
    zp_clear(&w->fa); zp_clear(&w->fb);
    zp_clear(&w->u); zp_clear(&w->v); zp_clear(&w->w); zp_clear(&w->form);
    zp_clear(&w->tmp);
    z_array_free(w->dpow, w->dpow_count);
    mpz_clears(w->d, w->c1, w->c2, w->t, (mpz_ptr)NULL);
    w->live = 0;
}

static int arc_init(arc_work *w, const spong_fence_plan *plan,
                    size_t pa_count, size_t pb_count) {
    memset(w, 0, sizeof(*w));
    size_t da = pa_count - 1, db = pb_count - 1;
    size_t top = plan->deg_a > plan->deg_b ? plan->deg_a : plan->deg_b;
    /* the field has degree at most (top + 1) db + 2 da; a form at most twice
       that plus the degree of the arc */
    size_t field = (top + 1) * db + 2 * da + 2;
    size_t cap = 2 * field + pa_count + pb_count + 4;
    mpz_inits(w->d, w->c1, w->c2, w->t, (mpz_ptr)NULL);
    w->live = 1;
    w->dpow_count =
        (plan->deg_b > plan->deg_a + 1 ? plan->deg_b : plan->deg_a + 1) + 1;
    w->dpow = z_array(w->dpow_count);
    if (w->dpow == NULL ||
        zp_init(&w->pa, cap) || zp_init(&w->pb, cap) ||
        zp_init(&w->dpa, cap) || zp_init(&w->dpb, cap) ||
        zp_init(&w->at, cap) || zp_init(&w->bt, cap) ||
        zp_init(&w->apt, cap) || zp_init(&w->bpt, cap) ||
        zp_init(&w->fa, cap) || zp_init(&w->fb, cap) ||
        zp_init(&w->u, cap) || zp_init(&w->v, cap) || zp_init(&w->w, cap) ||
        zp_init(&w->form, cap) || zp_init(&w->tmp, cap)) {
        if (w->dpow == NULL)
            w->dpow_count = 0;
        arc_clear(w);
        return SPONG_EXACT_ALLOCATION_FAILURE;
    }
    return SPONG_EXACT_OK;
}

/*
 * With w->pa, w->pb, w->d set (pa = w->pa / d, pb = w->pb / d, d > 0):
 * fill fa and fb with Fa and Fb along the arc times
 * den_a den_b d^m, m = max(deg B, deg A + 1).
 */
static int arc_field(arc_work *w, const spong_fence_plan *plan) {
    size_t m = w->dpow_count - 1;
    mpz_set_ui(w->dpow[0], 1);
    for (size_t j = 1; j <= m; ++j)
        mpz_mul(w->dpow[j], w->dpow[j - 1], w->d);
    if (zp_deriv(&w->dpa, &w->pa) || zp_deriv(&w->dpb, &w->pb) ||
        zp_compose(&w->at, &plan->a, &w->pb, w->dpow, &w->tmp, w->t) ||
        zp_compose(&w->bt, &plan->b, &w->pb, w->dpow, &w->tmp, w->t) ||
        zp_compose(&w->apt, &plan->da, &w->pb, w->dpow, &w->tmp, w->t) ||
        zp_compose(&w->bpt, &plan->db, &w->pb, w->dpow, &w->tmp, w->t))
        return SPONG_EXACT_INTERNAL_FAILURE;
    /* c1 = 2 den_a d^(m - deg B),  c2 = den_b d^(m - deg A - 1) */
    mpz_mul(w->c1, plan->den_a, w->dpow[m - plan->deg_b]);
    mpz_mul_2exp(w->c1, w->c1, 1);
    mpz_mul(w->c2, plan->den_b, w->dpow[m - plan->deg_a - 1]);
    /* Fa = 2 B - 2 a A  ->  c1 bt - 2 c2 pa at */
    w->fa.n = 0;
    mpz_mul_2exp(w->t, w->c2, 1);
    if (zp_addmul(&w->fa, &w->bt, w->c1) || zp_mul(&w->u, &w->pa, &w->at) ||
        zp_submul(&w->fa, &w->u, w->t))
        return SPONG_EXACT_INTERNAL_FAILURE;
    /* Fb = 2 a B' - a^2 A'  ->  c1 pa bpt - c2 pa^2 apt */
    w->fb.n = 0;
    if (zp_mul(&w->u, &w->pa, &w->bpt) || zp_addmul(&w->fb, &w->u, w->c1) ||
        zp_mul(&w->v, &w->pa, &w->pa) || zp_mul(&w->u, &w->v, &w->apt) ||
        zp_submul(&w->fb, &w->u, w->c2))
        return SPONG_EXACT_INTERNAL_FAILURE;
    return SPONG_EXACT_OK;
}

/* A rational from decimal text onto numerator / positive denominator. */
static int parse_rational(mpz_t num, mpz_t den, const char *numerator,
                          const char *denominator) {
    int status = parse_integer(num, numerator);
    if (status != SPONG_EXACT_OK)
        return status;
    return parse_denominator(den, denominator);
}

static int form_cross(arc_work *w) {
    zpoly *f = &w->form;
    f->n = 0;
    if (zp_mul(&w->u, &w->dpa, &w->fb) || zp_mul(&w->v, &w->dpb, &w->fa) ||
        zp_add(f, &w->u) || zp_sub(f, &w->v))
        return SPONG_EXACT_INTERNAL_FAILURE;
    return SPONG_EXACT_OK;
}

static int form_dot(arc_work *w) {
    zpoly *f = &w->form;
    f->n = 0;
    if (zp_mul(&w->u, &w->dpa, &w->fa) || zp_mul(&w->v, &w->dpb, &w->fb) ||
        zp_add(f, &w->u) || zp_add(f, &w->v))
        return SPONG_EXACT_INTERNAL_FAILURE;
    return SPONG_EXACT_OK;
}

/* n0 Fa + n1 Fb */
static int form_linear(arc_work *w, mpz_srcptr n0, mpz_srcptr n1) {
    zpoly *f = &w->form;
    f->n = 0;
    if (zp_addmul(f, &w->fa, n0) || zp_addmul(f, &w->fb, n1))
        return SPONG_EXACT_INTERNAL_FAILURE;
    return SPONG_EXACT_OK;
}

/* kd x^2 - kn y^2 with x = n0 Fa + n1 Fb, y = n0 Fb - n1 Fa */
static int form_cone(arc_work *w, mpz_srcptr n0, mpz_srcptr n1, mpz_srcptr kn,
                     mpz_srcptr kd) {
    zpoly *f = &w->form;
    f->n = 0;
    w->u.n = 0;
    w->v.n = 0;
    if (zp_addmul(&w->u, &w->fa, n0) || zp_addmul(&w->u, &w->fb, n1) ||
        zp_addmul(&w->v, &w->fb, n0) || zp_submul(&w->v, &w->fa, n1) ||
        zp_mul(&w->w, &w->u, &w->u) || zp_addmul(f, &w->w, kd) ||
        zp_mul(&w->w, &w->v, &w->v) || zp_submul(f, &w->w, kn))
        return SPONG_EXACT_INTERNAL_FAILURE;
    return SPONG_EXACT_OK;
}

static int arc_form(arc_work *w, const spong_fence_query *q) {
    if (q->form == SPONG_FENCE_CROSS)
        return form_cross(w);
    if (q->form == SPONG_FENCE_DOT)
        return form_dot(w);
    if (q->form != SPONG_FENCE_LINEAR && q->form != SPONG_FENCE_CONE)
        return SPONG_EXACT_INVALID_ARGUMENT;
    mpz_t n0, d0, n1, d1, kn, kd, lcm;
    mpz_inits(n0, d0, n1, d1, kn, kd, lcm, (mpz_ptr)NULL);
    int status = parse_rational(n0, d0, q->w0_numerator, q->w0_denominator);
    if (status == SPONG_EXACT_OK)
        status = parse_rational(n1, d1, q->w1_numerator, q->w1_denominator);
    if (status == SPONG_EXACT_OK) {
        /* w = (n0, n1) / lcm after this */
        mpz_lcm(lcm, d0, d1);
        mpz_divexact(d0, lcm, d0);
        mpz_mul(n0, n0, d0);
        mpz_divexact(d1, lcm, d1);
        mpz_mul(n1, n1, d1);
        if (q->form == SPONG_FENCE_LINEAR) {
            status = form_linear(w, n0, n1);
        } else {
            status = parse_rational(kn, kd, q->k_numerator, q->k_denominator);
            if (status == SPONG_EXACT_OK)
                status = form_cone(w, n0, n1, kn, kd);
        }
    }
    mpz_clears(n0, d0, n1, d1, kn, kd, lcm, (mpz_ptr)NULL);
    return status;
}

/* Rationals num[i] / den[i] onto the integers num[i] over the common d. */
static void common_denominator(mpz_t d, mpz_t *num_a, mpz_t *den_a, size_t na,
                               mpz_t *num_b, mpz_t *den_b, size_t nb,
                               mpz_t t) {
    mpz_set_ui(d, 1);
    for (size_t i = 0; i < na; ++i)
        mpz_lcm(d, d, den_a[i]);
    for (size_t i = 0; i < nb; ++i)
        mpz_lcm(d, d, den_b[i]);
    for (size_t i = 0; i < na; ++i) {
        mpz_divexact(t, d, den_a[i]);
        mpz_mul(num_a[i], num_a[i], t);
    }
    for (size_t i = 0; i < nb; ++i) {
        mpz_divexact(t, d, den_b[i]);
        mpz_mul(num_b[i], num_b[i], t);
    }
}

int spong_fence_plan_arc_signs_decimal(
        const spong_fence_plan *plan,
        const char *const *pa_numerators, const char *const *pa_denominators,
        size_t pa_count,
        const char *const *pb_numerators, const char *const *pb_denominators,
        size_t pb_count,
        const spong_fence_query *queries, size_t query_count,
        const spong_fence_policy *policy, spong_fence_sign *out) {
    if (out == NULL && query_count != 0)
        return SPONG_EXACT_INVALID_ARGUMENT;
    for (size_t i = 0; i < query_count; ++i)
        sign_clear(&out[i]);
    if (plan == NULL || pa_numerators == NULL || pb_numerators == NULL ||
        pa_count == 0 || pb_count == 0 ||
        (queries == NULL && query_count != 0))
        return SPONG_EXACT_INVALID_ARGUMENT;
    arc_work w;
    int status = arc_init(&w, plan, pa_count, pb_count);
    if (status != SPONG_EXACT_OK)
        return status;
    mpz_t *den_a = z_array(pa_count), *den_b = z_array(pb_count);
    if (den_a == NULL || den_b == NULL) {
        status = SPONG_EXACT_ALLOCATION_FAILURE;
    } else {
        status = parse_rationals(w.pa.c, den_a, pa_count, pa_numerators,
                                 pa_denominators);
        if (status == SPONG_EXACT_OK)
            status = parse_rationals(w.pb.c, den_b, pb_count, pb_numerators,
                                     pb_denominators);
    }
    if (status == SPONG_EXACT_OK) {
        w.pa.n = pa_count;
        w.pb.n = pb_count;
        common_denominator(w.d, w.pa.c, den_a, pa_count, w.pb.c, den_b,
                           pb_count, w.t);
        status = arc_field(&w, plan);
    }
    for (size_t i = 0; status == SPONG_EXACT_OK && i < query_count; ++i) {
        status = arc_form(&w, &queries[i]);
        if (status == SPONG_EXACT_OK)
            status = sign_unit(&w.form, policy, &out[i]);
        out[i].status = status;
    }
    z_array_free(den_a, pa_count);
    z_array_free(den_b, pb_count);
    arc_clear(&w);
    return status;
}

int spong_fence_plan_hermite_signs(
        const spong_fence_plan *plan,
        const double p0[2], const double m0[2],
        const double p1[2], const double m1[2],
        const spong_fence_policy *policy,
        spong_fence_sign *cross, spong_fence_sign *dot) {
    if (cross == NULL || dot == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    sign_clear(cross);
    sign_clear(dot);
    if (plan == NULL || p0 == NULL || m0 == NULL || p1 == NULL || m1 == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    for (int i = 0; i < 2; ++i)
        if (!isfinite(p0[i]) || !isfinite(m0[i]) || !isfinite(p1[i]) ||
            !isfinite(m1[i]))
            return SPONG_EXACT_INVALID_ARGUMENT;
    arc_work w;
    int status = arc_init(&w, plan, 4, 4);
    if (status != SPONG_EXACT_OK)
        return status;
    mpz_t *den = z_array(8);
    if (den == NULL) {
        arc_clear(&w);
        return SPONG_EXACT_ALLOCATION_FAILURE;
    }
    mpq_t q0, qm0, q1, qm1, c;
    mpq_inits(q0, qm0, q1, qm1, c, (mpq_ptr)NULL);
    for (int i = 0; i < 2; ++i) {
        zpoly *p = i == 0 ? &w.pa : &w.pb;
        mpz_t *d = den + 4 * i;
        mpq_set_d(q0, p0[i]);
        mpq_set_d(qm0, m0[i]);
        mpq_set_d(q1, p1[i]);
        mpq_set_d(qm1, m1[i]);
        mpz_set(p->c[0], mpq_numref(q0));
        mpz_set(d[0], mpq_denref(q0));
        mpz_set(p->c[1], mpq_numref(qm0));
        mpz_set(d[1], mpq_denref(qm0));
        /* 3 (p1 - p0) - 2 m0 - m1 */
        mpq_sub(c, q1, q0);
        mpq_add(c, c, c);
        mpq_add(c, c, q1);
        mpq_sub(c, c, q0);
        mpq_sub(c, c, qm0);
        mpq_sub(c, c, qm0);
        mpq_sub(c, c, qm1);
        mpz_set(p->c[2], mpq_numref(c));
        mpz_set(d[2], mpq_denref(c));
        /* 2 (p0 - p1) + m0 + m1 */
        mpq_sub(c, q0, q1);
        mpq_add(c, c, c);
        mpq_add(c, c, qm0);
        mpq_add(c, c, qm1);
        mpz_set(p->c[3], mpq_numref(c));
        mpz_set(d[3], mpq_denref(c));
        p->n = 4;
    }
    mpq_clears(q0, qm0, q1, qm1, c, (mpq_ptr)NULL);
    common_denominator(w.d, w.pa.c, den, 4, w.pb.c, den + 4, 4, w.t);
    status = arc_field(&w, plan);
    if (status == SPONG_EXACT_OK) {
        spong_fence_query q;
        memset(&q, 0, sizeof(q));
        q.form = SPONG_FENCE_CROSS;
        status = arc_form(&w, &q);
        if (status == SPONG_EXACT_OK)
            status = sign_unit(&w.form, policy, cross);
        cross->status = status;
    }
    if (status == SPONG_EXACT_OK) {
        spong_fence_query q;
        memset(&q, 0, sizeof(q));
        q.form = SPONG_FENCE_DOT;
        status = arc_form(&w, &q);
        if (status == SPONG_EXACT_OK)
            status = sign_unit(&w.form, policy, dot);
        dot->status = status;
    }
    z_array_free(den, 8);
    arc_clear(&w);
    return status;
}

/* ------------------------------------------------------------------ */
/* rational intervals                                                  */
/* ------------------------------------------------------------------ */

typedef struct {
    mpq_t lo, hi;
} qiv;

static void qiv_init(qiv *x) {
    mpq_init(x->lo);
    mpq_init(x->hi);
}

static void qiv_clear(qiv *x) {
    mpq_clear(x->lo);
    mpq_clear(x->hi);
}

static void qiv_add(qiv *r, const qiv *a, const qiv *b) {
    mpq_add(r->lo, a->lo, b->lo);
    mpq_add(r->hi, a->hi, b->hi);
}

static void qiv_sub(qiv *r, const qiv *a, const qiv *b) {
    mpq_t t;
    mpq_init(t);
    mpq_sub(t, a->lo, b->hi);
    mpq_sub(r->hi, a->hi, b->lo);
    mpq_set(r->lo, t);
    mpq_clear(t);
}

/* r = s a for a rational s of either sign */
static void qiv_scale(qiv *r, const qiv *a, mpq_srcptr s) {
    if (mpq_sgn(s) >= 0) {
        mpq_mul(r->lo, a->lo, s);
        mpq_mul(r->hi, a->hi, s);
    } else {
        mpq_t t;
        mpq_init(t);
        mpq_mul(t, a->hi, s);
        mpq_mul(r->hi, a->lo, s);
        mpq_set(r->lo, t);
        mpq_clear(t);
    }
}

static void qiv_shift(qiv *r, const qiv *a, mpq_srcptr s) {
    mpq_add(r->lo, a->lo, s);
    mpq_add(r->hi, a->hi, s);
}

static void qiv_mul(qiv *r, const qiv *a, const qiv *b) {
    mpq_t p[4];
    for (int i = 0; i < 4; ++i)
        mpq_init(p[i]);
    mpq_mul(p[0], a->lo, b->lo);
    mpq_mul(p[1], a->lo, b->hi);
    mpq_mul(p[2], a->hi, b->lo);
    mpq_mul(p[3], a->hi, b->hi);
    int lo = 0, hi = 0;
    for (int i = 1; i < 4; ++i) {
        if (mpq_cmp(p[i], p[lo]) < 0)
            lo = i;
        if (mpq_cmp(p[i], p[hi]) > 0)
            hi = i;
    }
    mpq_set(r->lo, p[lo]);
    mpq_set(r->hi, p[hi]);
    for (int i = 0; i < 4; ++i)
        mpq_clear(p[i]);
}

static void qiv_sq(qiv *r, const qiv *a) {
    mpq_t l, h;
    mpq_inits(l, h, (mpq_ptr)NULL);
    mpq_mul(l, a->lo, a->lo);
    mpq_mul(h, a->hi, a->hi);
    int straddles = mpq_sgn(a->lo) <= 0 && mpq_sgn(a->hi) >= 0;
    if (mpq_cmp(l, h) > 0)
        mpq_swap(l, h);
    if (straddles)
        mpq_set_ui(r->lo, 0, 1);
    else
        mpq_set(r->lo, l);
    mpq_set(r->hi, h);
    mpq_clears(l, h, (mpq_ptr)NULL);
}

/*
 * An enclosure of the range over x = [lo, hi] of the polynomial with integer
 * numerators p over the positive denominator den: the hull of its Bernstein
 * coefficients on x (its value when lo = hi).
 */
static int bern_range(qiv *r, const zpoly *p, mpz_srcptr den, const qiv *x) {
    mpq_set_ui(r->lo, 0, 1);
    mpq_set_ui(r->hi, 0, 1);
    if (p->n == 0)
        return SPONG_EXACT_OK;
    size_t n = p->n - 1;
    mpq_t t, w;
    mpq_inits(t, w, (mpq_ptr)NULL);
    mpq_sub(w, x->hi, x->lo);
    int status = SPONG_EXACT_OK;
    if (mpq_sgn(w) == 0) {
        /* Horner at the point */
        mpq_set_z(r->lo, p->c[n]);
        for (size_t k = n; k-- > 0;) {
            mpq_mul(r->lo, r->lo, x->lo);
            mpq_set_z(t, p->c[k]);
            mpq_add(r->lo, r->lo, t);
        }
        mpq_set_z(t, den);
        mpq_div(r->lo, r->lo, t);
        mpq_set(r->hi, r->lo);
    } else {
        /* lo = l / d, w = ww / d; q(s) = d^n p(lo + w s) in integers */
        zpoly inner, q, tmp;
        mpz_t d, z;
        mpz_inits(d, z, (mpz_ptr)NULL);
        mpz_t *dpow = z_array(n + 1), *beta = z_array(n + 1);
        int ok = zp_init(&inner, 2) == 0;
        ok = zp_init(&q, n + 1) == 0 && ok;
        ok = zp_init(&tmp, n + 2) == 0 && ok;
        if (!ok || dpow == NULL || beta == NULL) {
            status = SPONG_EXACT_ALLOCATION_FAILURE;
        } else {
            mpz_lcm(d, mpq_denref(x->lo), mpq_denref(w));
            mpz_divexact(z, d, mpq_denref(x->lo));
            mpz_mul(inner.c[0], mpq_numref(x->lo), z);
            mpz_divexact(z, d, mpq_denref(w));
            mpz_mul(inner.c[1], mpq_numref(w), z);
            inner.n = 2;
            mpz_set_ui(dpow[0], 1);
            for (size_t j = 1; j <= n; ++j)
                mpz_mul(dpow[j], dpow[j - 1], d);
            if (zp_compose(&q, p, &inner, dpow, &tmp, z) != 0 ||
                zp_grow(&q, n + 1) != 0) {
                status = SPONG_EXACT_INTERNAL_FAILURE;
            } else {
                beta_from_power(beta, &q);
                /* b_i = beta_i / C(n, i) */
                mpz_set_ui(z, 1);
                for (size_t i = 0; i <= n; ++i) {
                    mpq_set_num(t, beta[i]);
                    mpq_set_den(t, z);
                    mpq_canonicalize(t);
                    if (i == 0 || mpq_cmp(t, r->lo) < 0)
                        mpq_set(r->lo, t);
                    if (i == 0 || mpq_cmp(t, r->hi) > 0)
                        mpq_set(r->hi, t);
                    if (i < n) {
                        mpz_mul_ui(z, z, (unsigned long)(n - i));
                        mpz_divexact_ui(z, z, (unsigned long)(i + 1));
                    }
                }
                mpz_mul(z, dpow[n], den);
                mpq_set_z(t, z);
                mpq_div(r->lo, r->lo, t);
                mpq_div(r->hi, r->hi, t);
            }
        }
        zp_clear(&inner);
        zp_clear(&q);
        zp_clear(&tmp);
        z_array_free(dpow, n + 1);
        z_array_free(beta, n + 1);
        mpz_clears(d, z, (mpz_ptr)NULL);
    }
    mpq_clears(t, w, (mpq_ptr)NULL);
    return status;
}

/* ------------------------------------------------------------------ */
/* the launch block                                                    */
/* ------------------------------------------------------------------ */

typedef struct {
    const spong_fence_plan *plan;
    mpq_t x[4][2];           /* corners */
    mpq_t ds[2], dt[2], dst[2];   /* the bilinear map: x3 + u ds + v dt + uv dst */
    mpq_t ss[3], su[3], uu[3];    /* weights of (h11, h12, h22) in g_ss, g_su, g_uu */
    mpq_t k2, c, one_minus_k2, two_k2, two;
    mpq_t phi;               /* running bound of |F|^2 */
    uint32_t max_pieces;
    uint32_t pieces;
    int32_t status;
} cone_work;

static void cone_image(const cone_work *cw, mpq_t out[2], mpq_srcptr u,
                       mpq_srcptr v, mpq_t t) {
    for (int i = 0; i < 2; ++i) {
        mpq_mul(t, u, cw->ds[i]);
        mpq_add(out[i], cw->x[3][i], t);
        mpq_mul(t, v, cw->dt[i]);
        mpq_add(out[i], out[i], t);
        mpq_mul(t, u, v);
        mpq_mul(t, t, cw->dst[i]);
        mpq_add(out[i], out[i], t);
    }
}

/* g = w0 h11 + w1 h12 + w2 h22 */
static void cone_combine(qiv *g, mpq_t w[3], const qiv *h11,
                         const qiv *h12, const qiv *h22, qiv *t) {
    qiv_scale(g, h11, w[0]);
    qiv_scale(t, h12, w[1]);
    qiv_add(g, g, t);
    qiv_scale(t, h22, w[2]);
    qiv_add(g, g, t);
}

/*
 * (C2) on the image of [u0, u1] x [v0, v1].  Returns 1 when it holds there,
 * 0 when it is not shown, -1 on failure.  The second half of a split is
 * examined first; with max_pieces that order fixes the count.
 */
static int cone_piece(cone_work *cw, mpq_srcptr u0, mpq_srcptr u1,
                      mpq_srcptr v0, mpq_srcptr v1) {
    if (++cw->pieces > cw->max_pieces)
        return 0;
    const spong_fence_plan *plan = cw->plan;
    mpq_t z[4][2], t, lu, lv, mid;
    qiv a, b, ra, rap, rapp, rb, rbp, rbpp, h11, h12, h22, gss, gsu, guu;
    qiv t11, t22, t12, det, s1, s2, fa, fb, asq;
    qiv *all[] = {&a, &b, &ra, &rap, &rapp, &rb, &rbp, &rbpp, &h11, &h12,
                  &h22, &gss, &gsu, &guu, &t11, &t22, &t12, &det, &s1, &s2,
                  &fa, &fb, &asq};
    size_t count = sizeof(all) / sizeof(all[0]);
    for (size_t i = 0; i < count; ++i)
        qiv_init(all[i]);
    for (int i = 0; i < 4; ++i)
        mpq_inits(z[i][0], z[i][1], (mpq_ptr)NULL);
    mpq_inits(t, lu, lv, mid, (mpq_ptr)NULL);
    /* corner images in the order (u0,v0), (u0,v1), (u1,v0), (u1,v1) */
    cone_image(cw, z[0], u0, v0, t);
    cone_image(cw, z[1], u0, v1, t);
    cone_image(cw, z[2], u1, v0, t);
    cone_image(cw, z[3], u1, v1, t);
    mpq_set(a.lo, z[0][0]);
    mpq_set(a.hi, z[0][0]);
    mpq_set(b.lo, z[0][1]);
    mpq_set(b.hi, z[0][1]);
    for (int i = 1; i < 4; ++i) {
        if (mpq_cmp(z[i][0], a.lo) < 0)
            mpq_set(a.lo, z[i][0]);
        if (mpq_cmp(z[i][0], a.hi) > 0)
            mpq_set(a.hi, z[i][0]);
        if (mpq_cmp(z[i][1], b.lo) < 0)
            mpq_set(b.lo, z[i][1]);
        if (mpq_cmp(z[i][1], b.hi) > 0)
            mpq_set(b.hi, z[i][1]);
    }
    int result = -1;
    int status = bern_range(&ra, &plan->a, plan->den_a, &b);
    if (status == SPONG_EXACT_OK)
        status = bern_range(&rap, &plan->da, plan->den_a, &b);
    if (status == SPONG_EXACT_OK)
        status = bern_range(&rapp, &plan->dda, plan->den_a, &b);
    if (status == SPONG_EXACT_OK)
        status = bern_range(&rb, &plan->b, plan->den_b, &b);
    if (status == SPONG_EXACT_OK)
        status = bern_range(&rbp, &plan->db, plan->den_b, &b);
    if (status == SPONG_EXACT_OK)
        status = bern_range(&rbpp, &plan->ddb, plan->den_b, &b);
    if (status != SPONG_EXACT_OK) {
        cw->status = status;
        goto done;
    }
    qiv_sq(&asq, &a);
    /* h11 = 2 A,  h12 = 2 a A' - 2 B',  h22 = a^2 A'' - 2 a B'' */
    qiv_scale(&h11, &ra, cw->two);
    qiv_mul(&s1, &a, &rap);
    qiv_scale(&s1, &s1, cw->two);
    qiv_scale(&s2, &rbp, cw->two);
    qiv_sub(&h12, &s1, &s2);
    qiv_mul(&s1, &asq, &rapp);
    qiv_mul(&s2, &a, &rbpp);
    qiv_scale(&s2, &s2, cw->two);
    qiv_sub(&h22, &s1, &s2);
    cone_combine(&gss, cw->ss, &h11, &h12, &h22, &s1);
    cone_combine(&gsu, cw->su, &h11, &h12, &h22, &s1);
    cone_combine(&guu, cw->uu, &h11, &h12, &h22, &s1);
    /* t11 = 2 g_ss - c,  t22 = -2 k g_uu - c,  t12 = (1 - k) g_su */
    mpq_neg(t, cw->c);
    qiv_scale(&t11, &gss, cw->two);
    qiv_shift(&t11, &t11, t);
    mpq_neg(lu, cw->two_k2);
    qiv_scale(&t22, &guu, lu);
    qiv_shift(&t22, &t22, t);
    qiv_scale(&t12, &gsu, cw->one_minus_k2);
    qiv_mul(&det, &t11, &t22);
    qiv_sq(&s1, &t12);
    qiv_sub(&det, &det, &s1);
    if (mpq_sgn(t11.lo) > 0 && mpq_sgn(t22.lo) > 0 && mpq_sgn(det.lo) > 0) {
        /* Fa = 2 B - 2 a A,  Fb = 2 a B' - a^2 A' */
        qiv_scale(&s1, &rb, cw->two);
        qiv_mul(&s2, &a, &ra);
        qiv_scale(&s2, &s2, cw->two);
        qiv_sub(&fa, &s1, &s2);
        qiv_mul(&s1, &a, &rbp);
        qiv_scale(&s1, &s1, cw->two);
        qiv_mul(&s2, &asq, &rap);
        qiv_sub(&fb, &s1, &s2);
        qiv_sq(&s1, &fa);
        qiv_sq(&s2, &fb);
        qiv_add(&s1, &s1, &s2);
        if (mpq_cmp(s1.hi, cw->phi) > 0)
            mpq_set(cw->phi, s1.hi);
        result = 1;
        goto done;
    }
    /* not decided: halve across the longer image side, unless the piece
       is already smaller than 2^-40 both ways */
    mpq_set_ui(mid, 1, 1);
    mpq_div_2exp(mid, mid, 40);
    mpq_sub(lu, u1, u0);
    mpq_sub(lv, v1, v0);
    if (mpq_cmp(lu, mid) < 0 && mpq_cmp(lv, mid) < 0) {
        result = 0;
        goto done;
    }
    /* lu = extent of z[2] - z[0], lv = extent of z[1] - z[0], sup norm */
    mpq_sub(lu, z[2][0], z[0][0]);
    mpq_abs(lu, lu);
    mpq_sub(t, z[2][1], z[0][1]);
    mpq_abs(t, t);
    if (mpq_cmp(t, lu) > 0)
        mpq_set(lu, t);
    mpq_sub(lv, z[1][0], z[0][0]);
    mpq_abs(lv, lv);
    mpq_sub(t, z[1][1], z[0][1]);
    mpq_abs(t, t);
    if (mpq_cmp(t, lv) > 0)
        mpq_set(lv, t);
    if (mpq_cmp(lu, lv) >= 0) {
        mpq_add(mid, u0, u1);
        mpq_div_2exp(mid, mid, 1);
        result = cone_piece(cw, mid, u1, v0, v1);
        if (result == 1)
            result = cone_piece(cw, u0, mid, v0, v1);
    } else {
        mpq_add(mid, v0, v1);
        mpq_div_2exp(mid, mid, 1);
        result = cone_piece(cw, u0, u1, mid, v1);
        if (result == 1)
            result = cone_piece(cw, u0, u1, v0, mid);
    }
done:
    for (size_t i = 0; i < count; ++i)
        qiv_clear(all[i]);
    for (int i = 0; i < 4; ++i)
        mpq_clears(z[i][0], z[i][1], (mpq_ptr)NULL);
    mpq_clears(t, lu, lv, mid, (mpq_ptr)NULL);
    return result;
}

/* cross(x[j+1] - x[j], p - x[j]) */
static void edge_side(mpq_t r, mpq_t x[4][2], int j, mpq_t p[2],
                      mpq_t t1, mpq_t t2) {
    int k = (j + 1) % 4;
    mpq_sub(t1, x[k][0], x[j][0]);
    mpq_sub(t2, p[1], x[j][1]);
    mpq_mul(r, t1, t2);
    mpq_sub(t1, x[k][1], x[j][1]);
    mpq_sub(t2, p[0], x[j][0]);
    mpq_mul(t1, t1, t2);
    mpq_sub(r, r, t1);
}

/* The smallest double not below the nonnegative rational q. */
static double round_up(mpq_srcptr q) {
    double d = mpq_get_d(q);
    mpq_t back;
    mpq_init(back);
    mpq_set_d(back, d);
    if (mpq_cmp(back, q) < 0)
        d = nextafter(d, HUGE_VAL);
    mpq_clear(back);
    return d;
}

int spong_fence_plan_launch_block(
        const spong_fence_plan *plan, const spong_launch_block *block,
        const char *b_lo_numerator, const char *b_lo_denominator,
        const char *b_hi_numerator, const char *b_hi_denominator,
        const spong_launch_policy *policy, spong_launch_verdict *out) {
    if (out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    memset(out, 0, sizeof(*out));
    out->status = SPONG_EXACT_INVALID_ARGUMENT;
    if (plan == NULL || block == NULL)
        return out->status;
    for (int j = 0; j < 4; ++j)
        if (!isfinite(block->corner[j][0]) || !isfinite(block->corner[j][1]))
            return out->status;
    if (!isfinite(block->s[0]) || !isfinite(block->s[1]) ||
        !isfinite(block->kappa) || !isfinite(block->c) ||
        (block->s[0] == 0.0 && block->s[1] == 0.0) || !(block->kappa > 0.0) ||
        !(block->c > 0.0))
        return out->status;
    uint32_t max_depth = policy != NULL ? policy->max_depth : 10;
    uint32_t max_pieces = policy != NULL ? policy->max_pieces : 6000;
    spong_fence_policy edge_policy;
    edge_policy.max_depth = max_depth;
    edge_policy.max_coefficient_bits =
        policy != NULL ? policy->max_coefficient_bits : 0;

    cone_work cw;
    memset(&cw, 0, sizeof(cw));
    cw.plan = plan;
    cw.max_pieces = max_pieces;
    cw.status = SPONG_EXACT_OK;
    for (int j = 0; j < 4; ++j) {
        mpq_inits(cw.x[j][0], cw.x[j][1], (mpq_ptr)NULL);
        mpq_set_d(cw.x[j][0], block->corner[j][0]);
        mpq_set_d(cw.x[j][1], block->corner[j][1]);
    }
    for (int i = 0; i < 2; ++i)
        mpq_inits(cw.ds[i], cw.dt[i], cw.dst[i], (mpq_ptr)NULL);
    for (int i = 0; i < 3; ++i)
        mpq_inits(cw.ss[i], cw.su[i], cw.uu[i], (mpq_ptr)NULL);
    mpq_inits(cw.k2, cw.c, cw.one_minus_k2, cw.two_k2, cw.two, cw.phi,
              (mpq_ptr)NULL);
    mpq_t s0, s1, u0, u1, t1, t2, r, p[2];
    qiv bx, ra, rb, ax;
    mpz_t n0, n1, kn, kd, m0, m1, z;
    mpq_inits(s0, s1, u0, u1, t1, t2, r, p[0], p[1], (mpq_ptr)NULL);
    qiv_init(&bx);
    qiv_init(&ra);
    qiv_init(&rb);
    qiv_init(&ax);
    mpz_inits(n0, n1, kn, kd, m0, m1, z, (mpz_ptr)NULL);
    int status = SPONG_EXACT_OK;

    mpq_set_d(s0, block->s[0]);
    mpq_set_d(s1, block->s[1]);
    mpq_neg(u0, s1);                      /* u = (-s1, s0) */
    mpq_set(u1, s0);
    mpq_set_d(cw.k2, block->kappa);
    mpq_mul(cw.k2, cw.k2, cw.k2);
    mpq_set_d(cw.c, block->c);
    mpq_set_ui(cw.two, 2, 1);
    mpq_set_ui(t1, 1, 1);
    mpq_sub(cw.one_minus_k2, t1, cw.k2);
    mpq_mul(cw.two_k2, cw.two, cw.k2);

    /* strict convexity and the orientation */
    {
        int pos = 0, neg = 0;
        for (int j = 0; j < 4; ++j) {
            edge_side(r, cw.x, j, cw.x[(j + 2) % 4], t1, t2);
            if (mpq_sgn(r) > 0)
                ++pos;
            else if (mpq_sgn(r) < 0)
                ++neg;
        }
        out->orientation = pos == 4 ? 1 : (neg == 4 ? -1 : 0);
    }
    if (out->orientation == 0)
        goto finish;

    /* (C1): the box around (B/A, b), b in [b_lo, b_hi], strictly inside K */
    status = parse_rational(n0, n1, b_lo_numerator, b_lo_denominator);
    if (status == SPONG_EXACT_OK) {
        mpq_set_num(bx.lo, n0);
        mpq_set_den(bx.lo, n1);
        mpq_canonicalize(bx.lo);
        status = parse_rational(n0, n1, b_hi_numerator, b_hi_denominator);
    }
    if (status == SPONG_EXACT_OK) {
        mpq_set_num(bx.hi, n0);
        mpq_set_den(bx.hi, n1);
        mpq_canonicalize(bx.hi);
        if (mpq_cmp(bx.lo, bx.hi) > 0)
            status = SPONG_EXACT_INVALID_ARGUMENT;
    }
    if (status == SPONG_EXACT_OK)
        status = bern_range(&ra, &plan->a, plan->den_a, &bx);
    if (status == SPONG_EXACT_OK)
        status = bern_range(&rb, &plan->b, plan->den_b, &bx);
    if (status != SPONG_EXACT_OK)
        goto finish;
    if (mpq_sgn(ra.lo) > 0) {
        /* the four quotients of the ends enclose B/A since A > 0 */
        mpq_div(ax.lo, rb.lo, ra.lo);
        mpq_set(ax.hi, ax.lo);
        mpq_srcptr num[2] = {rb.lo, rb.hi}, den[2] = {ra.lo, ra.hi};
        for (int i = 0; i < 2; ++i)
            for (int k = 0; k < 2; ++k) {
                mpq_div(t1, num[i], den[k]);
                if (mpq_cmp(t1, ax.lo) < 0)
                    mpq_set(ax.lo, t1);
                if (mpq_cmp(t1, ax.hi) > 0)
                    mpq_set(ax.hi, t1);
            }
        int inside = 1;
        mpq_srcptr as[2] = {ax.lo, ax.hi}, bs[2] = {bx.lo, bx.hi};
        for (int i = 0; i < 2 && inside; ++i)
            for (int k = 0; k < 2 && inside; ++k) {
                mpq_set(p[0], as[i]);
                mpq_set(p[1], bs[k]);
                for (int j = 0; j < 4; ++j) {
                    edge_side(r, cw.x, j, p, t1, t2);
                    if (mpq_sgn(r) * out->orientation <= 0) {
                        inside = 0;
                        break;
                    }
                }
            }
        out->saddle_inside = inside;
    }
    if (!out->saddle_inside)
        goto finish;

    /* (C3), (C4): the four edges */
    {
        /* s and kappa^2 as integers over positive denominators */
        mpz_lcm(z, mpq_denref(s0), mpq_denref(s1));
        mpz_divexact(n0, z, mpq_denref(s0));
        mpz_mul(n0, n0, mpq_numref(s0));
        mpz_divexact(n1, z, mpq_denref(s1));
        mpz_mul(n1, n1, mpq_numref(s1));
        mpz_neg(m0, n1);                  /* u = (-n1, n0) on the same scale */
        mpz_set(m1, n0);
        mpz_set(kn, mpq_numref(cw.k2));
        mpz_set(kd, mpq_denref(cw.k2));
        mpz_t den[4];
        for (int i = 0; i < 4; ++i)
            mpz_init(den[i]);
        int all = 1;
        for (int j = 0; j < 4 && status == SPONG_EXACT_OK; ++j) {
            int k = (j + 1) % 4;
            arc_work w;
            status = arc_init(&w, plan, 2, 2);
            if (status != SPONG_EXACT_OK)
                break;
            for (int i = 0; i < 2; ++i) {
                zpoly *q = i == 0 ? &w.pa : &w.pb;
                mpq_sub(t1, cw.x[k][i], cw.x[j][i]);
                mpz_set(q->c[0], mpq_numref(cw.x[j][i]));
                mpz_set(den[2 * i], mpq_denref(cw.x[j][i]));
                mpz_set(q->c[1], mpq_numref(t1));
                mpz_set(den[2 * i + 1], mpq_denref(t1));
                q->n = 2;
            }
            common_denominator(w.d, w.pa.c, den, 2, w.pb.c, den + 2, 2, w.t);
            status = arc_field(&w, plan);
            spong_fence_sign sq, su, sc;
            sign_clear(&sq);
            sign_clear(&su);
            sign_clear(&sc);
            if (status == SPONG_EXACT_OK)
                status = form_cone(&w, n0, n1, kn, kd);
            if (status == SPONG_EXACT_OK)
                status = sign_unit(&w.form, &edge_policy, &sq);
            if (status == SPONG_EXACT_OK)
                status = form_linear(&w, m0, m1);
            if (status == SPONG_EXACT_OK)
                status = sign_unit(&w.form, &edge_policy, &su);
            if (status == SPONG_EXACT_OK)
                status = form_cross(&w);
            if (status == SPONG_EXACT_OK)
                status = sign_unit(&w.form, &edge_policy, &sc);
            arc_clear(&w);
            if (status != SPONG_EXACT_OK)
                break;
            int outward = sc.resolved && sc.sign == -out->orientation;
            int ok;
            if (j == 0)
                ok = out->exit[0] = su.resolved && su.sign == 1 && outward;
            else if (j == 2)
                ok = out->exit[1] = su.resolved && su.sign == -1 && outward;
            else
                ok = out->side[j == 1 ? 0 : 1] = sq.resolved && sq.sign == 1;
            if (!ok)
                all = 0;
        }
        for (int i = 0; i < 4; ++i)
            mpz_clear(den[i]);
        if (status != SPONG_EXACT_OK || !all)
            goto finish;
    }

    /* (C2) */
    for (int i = 0; i < 2; ++i) {
        mpq_sub(cw.ds[i], cw.x[0][i], cw.x[3][i]);
        mpq_sub(cw.dt[i], cw.x[2][i], cw.x[3][i]);
        mpq_sub(cw.dst[i], cw.x[1][i], cw.x[0][i]);
        mpq_sub(cw.dst[i], cw.dst[i], cw.x[2][i]);
        mpq_add(cw.dst[i], cw.dst[i], cw.x[3][i]);
    }
    /* g_ss = s0^2 h11 + 2 s0 s1 h12 + s1^2 h22, and so on */
    mpq_mul(cw.ss[0], s0, s0);
    mpq_mul(cw.ss[1], s0, s1);
    mpq_mul(cw.ss[1], cw.ss[1], cw.two);
    mpq_mul(cw.ss[2], s1, s1);
    mpq_mul(cw.su[0], s0, u0);
    mpq_mul(cw.su[1], s0, u1);
    mpq_mul(t1, s1, u0);
    mpq_add(cw.su[1], cw.su[1], t1);
    mpq_mul(cw.su[2], s1, u1);
    mpq_mul(cw.uu[0], u0, u0);
    mpq_mul(cw.uu[1], u0, u1);
    mpq_mul(cw.uu[1], cw.uu[1], cw.two);
    mpq_mul(cw.uu[2], u1, u1);
    {
        mpq_t zero, one;
        mpq_inits(zero, one, (mpq_ptr)NULL);
        mpq_set_ui(one, 1, 1);
        int held = cone_piece(&cw, zero, one, zero, one);
        mpq_clears(zero, one, (mpq_ptr)NULL);
        out->pieces = cw.pieces;
        if (held < 0) {
            status = cw.status != SPONG_EXACT_OK ? cw.status
                                                 : SPONG_EXACT_INTERNAL_FAILURE;
        } else if (held == 1) {
            out->cone = 1;
            out->speed2_bound = round_up(cw.phi);
        }
    }

finish:
    out->status = status;
    for (int j = 0; j < 4; ++j)
        mpq_clears(cw.x[j][0], cw.x[j][1], (mpq_ptr)NULL);
    for (int i = 0; i < 2; ++i)
        mpq_clears(cw.ds[i], cw.dt[i], cw.dst[i], (mpq_ptr)NULL);
    for (int i = 0; i < 3; ++i)
        mpq_clears(cw.ss[i], cw.su[i], cw.uu[i], (mpq_ptr)NULL);
    mpq_clears(cw.k2, cw.c, cw.one_minus_k2, cw.two_k2, cw.two, cw.phi,
               (mpq_ptr)NULL);
    mpq_clears(s0, s1, u0, u1, t1, t2, r, p[0], p[1], (mpq_ptr)NULL);
    qiv_clear(&bx);
    qiv_clear(&ra);
    qiv_clear(&rb);
    qiv_clear(&ax);
    mpz_clears(n0, n1, kn, kd, m0, m1, z, (mpz_ptr)NULL);
    return status;
}

/* ------------------------------------------------------------------ */
/* a cell of the graph chart                                           */
/* ------------------------------------------------------------------ */

struct spong_fence_width {
    mpq_t e;                 /* positive, or 0: nothing held */
};

int spong_fence_width_create(spong_fence_width **width) {
    if (width == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    *width = NULL;
    spong_fence_width *w = (spong_fence_width *)malloc(sizeof(*w));
    if (w == NULL)
        return SPONG_EXACT_ALLOCATION_FAILURE;
    mpq_init(w->e);
    *width = w;
    return SPONG_EXACT_OK;
}

void spong_fence_width_destroy(spong_fence_width *width) {
    if (width == NULL)
        return;
    mpq_clear(width->e);
    free(width);
}

int spong_fence_width_set_decimal(spong_fence_width *width,
                                  const char *numerator,
                                  const char *denominator) {
    if (width == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    mpq_t q;
    mpq_init(q);
    int status = parse_rational(mpq_numref(q), mpq_denref(q), numerator,
                                denominator);
    if (status == SPONG_EXACT_OK) {
        mpq_canonicalize(q);
        if (mpq_sgn(q) > 0)
            mpq_set(width->e, q);
        else
            status = SPONG_EXACT_INVALID_ARGUMENT;
    }
    mpq_clear(q);
    return status;
}

static char *z_text(mpz_srcptr z) {
    char *text = (char *)malloc(mpz_sizeinbase(z, 10) + 2);
    if (text != NULL)
        mpz_get_str(text, 10, z);
    return text;
}

int spong_fence_width_decimal(const spong_fence_width *width,
                              char **numerator, char **denominator) {
    if (numerator != NULL)
        *numerator = NULL;
    if (denominator != NULL)
        *denominator = NULL;
    if (width == NULL || numerator == NULL || denominator == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    *numerator = z_text(mpq_numref(width->e));
    *denominator = z_text(mpq_denref(width->e));
    if (*numerator == NULL || *denominator == NULL) {
        free(*numerator);
        free(*denominator);
        *numerator = NULL;
        *denominator = NULL;
        return SPONG_EXACT_ALLOCATION_FAILURE;
    }
    return SPONG_EXACT_OK;
}

void spong_fence_text_free(char *text) {
    free(text);
}

struct spong_graph_record {
    int held;                /* a proved cell has been stored */
    double slope[2];
    mpq_t q[3];              /* t_in, e_in, e_out */
};

int spong_graph_record_create(spong_graph_record **record) {
    if (record == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    *record = NULL;
    spong_graph_record *r = (spong_graph_record *)malloc(sizeof(*r));
    if (r == NULL)
        return SPONG_EXACT_ALLOCATION_FAILURE;
    r->held = 0;
    r->slope[0] = r->slope[1] = 0.0;
    for (int i = 0; i < 3; ++i)
        mpq_init(r->q[i]);
    *record = r;
    return SPONG_EXACT_OK;
}

void spong_graph_record_destroy(spong_graph_record *record) {
    if (record == NULL)
        return;
    for (int i = 0; i < 3; ++i)
        mpq_clear(record->q[i]);
    free(record);
}

int spong_graph_record_slopes(const spong_graph_record *record,
                              double slope[2]) {
    if (record == NULL || slope == NULL || !record->held)
        return SPONG_EXACT_INVALID_ARGUMENT;
    slope[0] = record->slope[0];
    slope[1] = record->slope[1];
    return SPONG_EXACT_OK;
}

int spong_graph_record_decimal(const spong_graph_record *record, int32_t which,
                               char **numerator, char **denominator) {
    if (numerator != NULL)
        *numerator = NULL;
    if (denominator != NULL)
        *denominator = NULL;
    if (record == NULL || numerator == NULL || denominator == NULL ||
        !record->held || which < SPONG_GRAPH_T_IN || which > SPONG_GRAPH_E_OUT)
        return SPONG_EXACT_INVALID_ARGUMENT;
    *numerator = z_text(mpq_numref(record->q[which]));
    *denominator = z_text(mpq_denref(record->q[which]));
    if (*numerator == NULL || *denominator == NULL) {
        free(*numerator);
        free(*denominator);
        *numerator = NULL;
        *denominator = NULL;
        return SPONG_EXACT_ALLOCATION_FAILURE;
    }
    return SPONG_EXACT_OK;
}

/* The double nearest the rational q, ties to even. */
static double q_nearest(mpq_srcptr q) {
    int sgn = mpq_sgn(q);
    if (sgn == 0)
        return 0.0;
    mpz_t n, num, den, m, r;
    mpz_inits(n, num, den, m, r, (mpz_ptr)NULL);
    mpz_abs(n, mpq_numref(q));
    /* m = floor(|q| 2^-e) with 53 bits, or fewer where |q| is subnormal */
    long e = (long)mpz_sizeinbase(n, 2) - (long)mpz_sizeinbase(mpq_denref(q), 2) - 53;
    if (e < -1074)
        e = -1074;
    for (;;) {
        if (e >= 0) {
            mpz_set(num, n);
            mpz_mul_2exp(den, mpq_denref(q), (mp_bitcnt_t)e);
        } else {
            mpz_mul_2exp(num, n, (mp_bitcnt_t)(-e));
            mpz_set(den, mpq_denref(q));
        }
        mpz_fdiv_qr(m, r, num, den);
        if (mpz_sizeinbase(m, 2) <= 53)
            break;
        ++e;
    }
    mpz_mul_2exp(r, r, 1);
    int half = mpz_cmp(r, den);
    if (half > 0 || (half == 0 && mpz_odd_p(m)))
        mpz_add_ui(m, m, 1);
    double v = ldexp(mpz_get_d(m), (int)e);
    mpz_clears(n, num, den, m, r, (mpz_ptr)NULL);
    return sgn > 0 ? v : -v;
}

/* The gap from the finite x >= 0 to the next double above it. */
static double gap_above(double x) {
    uint64_t u;
    double next;
    memcpy(&u, &x, sizeof(u));
    ++u;
    memcpy(&next, &u, sizeof(next));
    return next - x;
}

/* r = p(t), p with n >= 1 ascending coefficients; r is not t. */
static void qp_eval(mpq_t r, mpq_t *p, size_t n, mpq_srcptr t) {
    mpq_set(r, p[n - 1]);
    for (size_t i = n - 1; i-- > 0;) {
        mpq_mul(r, r, t);
        mpq_add(r, r, p[i]);
    }
}

/* out(s) = p(lin[0] + lin[1] s); n coefficients each, out is not p. */
static void qp_compose(mpq_t *out, mpq_t *p, size_t n, mpq_t *lin, mpq_t t) {
    for (size_t i = 0; i < n; ++i)
        mpq_set_ui(out[i], 0, 1);
    for (size_t k = n; k-- > 0;) {
        for (size_t i = n; i-- > 0;) {
            mpq_mul(out[i], out[i], lin[0]);
            if (i > 0) {
                mpq_mul(t, out[i - 1], lin[1]);
                mpq_add(out[i], out[i], t);
            }
        }
        mpq_add(out[0], out[0], p[k]);
    }
}

/* Sign on [0, 1] of p' x F along the arc with rational coefficients. */
static int arc_cross_q(const spong_fence_plan *plan, mpq_t *pa, size_t na,
                       mpq_t *pb, size_t nb, const spong_fence_policy *policy,
                       spong_fence_sign *out) {
    sign_clear(out);
    while (na > 1 && mpq_sgn(pa[na - 1]) == 0)
        --na;
    while (nb > 1 && mpq_sgn(pb[nb - 1]) == 0)
        --nb;
    arc_work w;
    int status = arc_init(&w, plan, na, nb);
    if (status != SPONG_EXACT_OK) {
        out->status = status;
        return status;
    }
    mpz_set_ui(w.d, 1);
    for (size_t i = 0; i < na; ++i)
        mpz_lcm(w.d, w.d, mpq_denref(pa[i]));
    for (size_t i = 0; i < nb; ++i)
        mpz_lcm(w.d, w.d, mpq_denref(pb[i]));
    for (size_t i = 0; i < na; ++i) {
        mpz_divexact(w.t, w.d, mpq_denref(pa[i]));
        mpz_mul(w.pa.c[i], mpq_numref(pa[i]), w.t);
    }
    for (size_t i = 0; i < nb; ++i) {
        mpz_divexact(w.t, w.d, mpq_denref(pb[i]));
        mpz_mul(w.pb.c[i], mpq_numref(pb[i]), w.t);
    }
    w.pa.n = na;
    w.pb.n = nb;
    status = arc_field(&w, plan);
    if (status == SPONG_EXACT_OK)
        status = form_cross(&w);
    if (status == SPONG_EXACT_OK)
        status = sign_unit(&w.form, policy, out);
    out->status = status;
    arc_clear(&w);
    return status;
}

/* Sign on [0, 1] of the polynomial with n rational coefficients. */
static int sign_unit_q(mpq_t *p, size_t n, const spong_fence_policy *policy,
                       spong_fence_sign *out) {
    sign_clear(out);
    zpoly c;
    if (zp_init(&c, n) != 0) {
        out->status = SPONG_EXACT_ALLOCATION_FAILURE;
        return out->status;
    }
    mpz_t lcm, t;
    mpz_init_set_ui(lcm, 1);
    mpz_init(t);
    for (size_t i = 0; i < n; ++i)
        mpz_lcm(lcm, lcm, mpq_denref(p[i]));
    for (size_t i = 0; i < n; ++i) {
        mpz_divexact(t, lcm, mpq_denref(p[i]));
        mpz_mul(c.c[i], mpq_numref(p[i]), t);
    }
    mpz_clears(lcm, t, (mpz_ptr)NULL);
    c.n = n;
    int status = sign_unit(&c, policy, out);
    out->status = status;
    zp_clear(&c);
    return status;
}

static void q_floor_at(mpq_t e, mpq_srcptr floor) {
    if (mpq_cmp(e, floor) < 0)
        mpq_set(e, floor);
}

enum { GRAPH_Q = 64 };

static mpq_t *plan_q(const zpoly *z, mpz_srcptr den, size_t *n);
static mpq_t *q_array(size_t n);
static void q_array_free(mpq_t *q, size_t n);

/* An interval of b that holds the proved cell, a little wider than its hull,
   and whether B N keeps one sign on it. */
static int graph_free(const spong_fence_plan *plan, int xi, mpq_t *hs, mpq_t *xs,
                      mpq_t *es, const spong_fence_policy *policy,
                      spong_graph_cell *out) {
    mpq_t jlo, jhi, c, k;
    mpq_inits(jlo, jhi, c, k, (mpq_ptr)NULL);
    if (xi == 1) {                          /* x is b: the two rungs */
        mpq_set(jlo, xs[0]);
        mpq_add(jhi, xs[0], xs[1]);
        if (mpq_cmp(jlo, jhi) > 0)
            mpq_swap(jlo, jhi);
    } else {                                /* y is b: the Bezier points of h +- e */
        int first = 1;
        for (int sgn = -1; sgn <= 1; sgn += 2)
            for (int pt = 0; pt < 4; ++pt) {
                /* weights of the cubic's coefficients at the Bezier point pt, in thirds */
                static const unsigned long W[4][4] = {
                    {3, 0, 0, 0}, {3, 1, 0, 0}, {3, 2, 1, 0}, {3, 3, 3, 3}};
                mpq_set_ui(c, 0, 1);
                for (int i = 0; i < 4; ++i) {
                    mpq_set(k, hs[i]);
                    if (i < 2) {
                        if (sgn > 0)
                            mpq_add(k, k, es[i]);
                        else
                            mpq_sub(k, k, es[i]);
                    }
                    mpq_t w;
                    mpq_init(w);
                    mpq_set_ui(w, W[pt][i], 3);
                    mpq_canonicalize(w);
                    mpq_mul(k, k, w);
                    mpq_clear(w);
                    mpq_add(c, c, k);
                }
                if (first || mpq_cmp(c, jlo) < 0)
                    mpq_set(jlo, c);
                if (first || mpq_cmp(c, jhi) > 0)
                    mpq_set(jhi, c);
                first = 0;
            }
    }
    mpq_neg(c, jlo);
    out->free_lo = nextafter(-round_up(c), -HUGE_VAL);
    out->free_hi = nextafter(round_up(jhi), HUGE_VAL);
    mpq_clears(jlo, jhi, c, k, (mpq_ptr)NULL);
    int32_t sign = 0;
    int status = spong_fence_plan_free(plan, out->free_lo, out->free_hi, policy, &sign);
    out->free = status == SPONG_EXACT_OK && sign != 0;
    return status;
}

int spong_fence_plan_graph_cell(
        const spong_fence_plan *plan, const spong_graph_request *rq,
        spong_fence_width *width, const spong_fence_policy *policy,
        spong_graph_record *record, spong_graph_cell *out) {
    static const unsigned long SHRINK_NUM[6] = {1, 1, 1, 4, 16, 64};
    static const unsigned long SHRINK_DEN[6] = {1, 4, 16, 1, 1, 1};
    static const unsigned long WINDOW_NUM[4] = {9, 2, 8, 32};
    static const unsigned long WINDOW_DEN[4] = {8, 1, 1, 1};
    static const unsigned long FRESH_POWER[6] = {1, 2, 3, 5, 8, 11};
    if (out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    memset(out, 0, sizeof(*out));
    out->status = SPONG_EXACT_INVALID_ARGUMENT;
    if (plan == NULL || rq == NULL || width == NULL ||
        (rq->chart != 0 && rq->chart != 1) || rq->slope_count > 2 ||
        rq->entry < SPONG_GRAPH_CONTINUE || rq->entry > SPONG_GRAPH_FRESH)
        return out->status;
    const int xi = rq->chart, yi = 1 - rq->chart;
    const int windowed =
        rq->entry == SPONG_GRAPH_WINDOW || rq->entry == SPONG_GRAPH_EDGE;
    int finite = isfinite(rq->v0[0]) && isfinite(rq->v0[1]) &&
                 isfinite(rq->v1[0]) && isfinite(rq->v1[1]);
    for (uint32_t k = 0; k < rq->slope_count; ++k)
        finite = finite && isfinite(rq->slope[k][0]) && isfinite(rq->slope[k][1]);
    if (windowed)
        finite = finite && isfinite(rq->point[0][0]) && isfinite(rq->point[0][1]) &&
                 isfinite(rq->point[1][0]) && isfinite(rq->point[1][1]);
    if (rq->entry == SPONG_GRAPH_FRESH)
        finite = finite && isfinite(rq->scale);
    if (!finite ||
        (rq->entry == SPONG_GRAPH_CONTINUE && mpq_sgn(width->e) <= 0))
        return out->status;
    out->status = SPONG_EXACT_OK;
    if (rq->v0[xi] == rq->v1[xi])
        return out->status;
    double g0 = gap_above(fabs(rq->v0[yi])), g1 = gap_above(fabs(rq->v1[yi]));
    double least = 64.0 * (g0 > g1 ? g0 : g1);
    if (!isfinite(least)) {
        out->status = SPONG_EXACT_INVALID_ARGUMENT;
        return out->status;
    }

    mpq_t q[GRAPH_Q];
    for (int i = 0; i < GRAPH_Q; ++i)
        mpq_init(q[i]);
    mpq_ptr x0 = q[0], x1 = q[1], y0 = q[2], y1 = q[3], dx = q[4];
    mpq_ptr floor_e = q[5], t_in = q[6], need = q[7], t = q[8], u = q[9];
    mpq_ptr v = q[10], e_out = q[12], m0 = q[13], m1 = q[14], c = q[15];
    mpq_ptr tmin = q[16], tmax = q[17], rest = q[18], half = q[20];
    mpq_t *xe = q + 19;                     /* a rung's abscissa: one coefficient */
    mpq_t *h = q + 21, *hs = q + 25, *xs = q + 29, *es = q + 31, *ys = q + 33;
    mpq_t *rung = q + 37, *tt = q + 39, *off = q + 41, *wid = q + 45;
    mpq_t *tp = q + 47, *pol = q + 49, *e_ins = q + 53, *comp = q + 59;

    mpq_set_d(x0, rq->v0[xi]);
    mpq_set_d(x1, rq->v1[xi]);
    mpq_set_d(y0, rq->v0[yi]);
    mpq_set_d(y1, rq->v1[yi]);
    mpq_sub(dx, x1, x0);
    mpq_set_d(floor_e, least);
    const int sigma = mpq_sgn(dx);
    const int rung_sign = xi == 1 ? sigma : -sigma;
    int status = SPONG_EXACT_OK, proved = 0;
    spong_fence_sign sg;

    for (uint32_t k = 0;
         k < rq->slope_count && !proved && status == SPONG_EXACT_OK; ++k) {
        mpq_set_d(m0, rq->slope[k][0]);
        mpq_set_d(m1, rq->slope[k][1]);
        mpq_mul(u, m0, dx);
        mpq_mul(v, m1, dx);
        /* h = y0 + u t + (3 (y1 - y0) - 2 u - v) t^2 + (2 (y0 - y1) + u + v) t^3 */
        mpq_set(h[0], y0);
        mpq_set(h[1], u);
        mpq_sub(t, y1, y0);
        mpq_set_ui(c, 3, 1);
        mpq_mul(h[2], t, c);
        mpq_sub(h[2], h[2], u);
        mpq_sub(h[2], h[2], u);
        mpq_sub(h[2], h[2], v);
        mpq_sub(t, y0, y1);
        mpq_add(h[3], t, t);
        mpq_add(h[3], h[3], u);
        mpq_add(h[3], h[3], v);

        size_t n_e = 0;
        mpq_set_ui(t_in, 0, 1);
        if (rq->entry == SPONG_GRAPH_CONTINUE) {
            mpq_set(e_ins[0], width->e);
            n_e = 1;
        } else if (rq->entry == SPONG_GRAPH_FRESH) {
            mpq_set_d(u, rq->scale);
            for (size_t i = 0; i < 6; ++i) {
                mpz_set_ui(mpq_numref(c), 3);
                mpz_ui_pow_ui(mpq_denref(c), 10, FRESH_POWER[i]);
                mpq_canonicalize(c);
                mpq_mul(e_ins[i], u, c);
                q_floor_at(e_ins[i], floor_e);
            }
            n_e = 6;
        } else {
            mpq_set_ui(need, 0, 1);
            for (int j = 0; j < 2; ++j) {
                mpq_set_d(t, rq->point[j][xi]);
                mpq_sub(t, t, x0);
                mpq_div(t, t, dx);
                if (j == 0 || mpq_cmp(t, tmin) < 0)
                    mpq_set(tmin, t);
                if (j == 0 || mpq_cmp(t, tmax) > 0)
                    mpq_set(tmax, t);
                qp_eval(u, h, 4, t);
                mpq_set_d(v, rq->point[j][yi]);
                mpq_sub(u, v, u);
                mpq_abs(u, u);
                if (mpq_cmp(u, need) > 0)
                    mpq_set(need, u);
            }
            mpq_set_si(c, -1, 2);
            if (rq->entry == SPONG_GRAPH_EDGE) {
                mpq_set(t_in, tmin);
                if (mpq_cmp(t_in, c) < 0 || !(mpq_cmp_ui(tmax, 1, 1) < 0))
                    continue;
            } else {
                if (mpq_sgn(tmin) < 0)
                    mpq_set(t_in, tmin);
                if (mpq_cmp(t_in, c) < 0)
                    continue;
                if (mpq_sgn(t_in) < 0) {
                    mpq_set_ui(c, 9, 8);
                    mpq_mul(t_in, t_in, c);
                }
            }
            /* the smallest window first: the channel between the backbone
               and the b-nullcline can be barely wider than the window */
            for (size_t i = 0; i < 4; ++i) {
                mpq_set_ui(c, WINDOW_NUM[i], WINDOW_DEN[i]);
                mpq_mul(e_ins[i], need, c);
                q_floor_at(e_ins[i], floor_e);
            }
            n_e = 4;
        }
        /* t = t_in + (1 - t_in) s along the cell, s in [0, 1] */
        mpq_set_ui(c, 1, 1);
        mpq_sub(rest, c, t_in);
        mpq_set(tt[0], t_in);
        mpq_set(tt[1], rest);
        qp_compose(hs, h, 4, tt, t);
        mpq_mul(xs[0], t_in, dx);
        mpq_add(xs[0], xs[0], x0);
        mpq_mul(xs[1], rest, dx);

        for (size_t ie = 0; ie < n_e && !proved && status == SPONG_EXACT_OK; ++ie) {
            for (size_t ir = 0; ir < 6 && !proved && status == SPONG_EXACT_OK; ++ir) {
                mpq_set_ui(c, SHRINK_NUM[ir], SHRINK_DEN[ir]);
                mpq_mul(e_out, e_ins[ie], c);
                q_floor_at(e_out, floor_e);
                mpq_set(es[0], e_ins[ie]);
                mpq_sub(es[1], e_out, e_ins[ie]);
                int ok = 1;
                /* the fences y = h + e and y = h - e */
                for (int f = 0; f < 2 && ok; ++f) {
                    int want = (f == 0 ? 1 : -1) * rung_sign;
                    if (f == 0) {
                        mpq_add(ys[0], hs[0], es[0]);
                        mpq_add(ys[1], hs[1], es[1]);
                    } else {
                        mpq_sub(ys[0], hs[0], es[0]);
                        mpq_sub(ys[1], hs[1], es[1]);
                    }
                    mpq_set(ys[2], hs[2]);
                    mpq_set(ys[3], hs[3]);
                    ++out->tests;
                    status = xi == 1
                        ? arc_cross_q(plan, ys, 4, xs, 2, policy, &sg)
                        : arc_cross_q(plan, xs, 2, ys, 4, policy, &sg);
                    if (status != SPONG_EXACT_OK ||
                        !(sg.resolved && sg.sign == want))
                        ok = 0;
                }
                /* the two ends of the cell: the flow crosses them forward */
                for (int end = 0; end < 2 && ok; ++end) {
                    if (end == 0) {
                        mpq_set(xe[0], xs[0]);
                        mpq_set(u, hs[0]);
                        mpq_set(half, es[0]);
                    } else {
                        mpq_add(xe[0], xs[0], xs[1]);
                        mpq_add(u, hs[0], hs[1]);
                        mpq_add(u, u, hs[2]);
                        mpq_add(u, u, hs[3]);
                        mpq_add(half, es[0], es[1]);
                    }
                    mpq_sub(rung[0], u, half);
                    mpq_add(rung[1], half, half);
                    ++out->tests;
                    status = xi == 1
                        ? arc_cross_q(plan, rung, 2, xe, 1, policy, &sg)
                        : arc_cross_q(plan, xe, 1, rung, 2, policy, &sg);
                    if (status != SPONG_EXACT_OK ||
                        !(sg.resolved && sg.sign == rung_sign))
                        ok = 0;
                }
                if (ok && rq->entry == SPONG_GRAPH_EDGE) {
                    /* the whole edge inside the fences: |y - h(x)| < e(x)
                       along it, in the edge's own parameter */
                    mpq_set_d(tp[0], rq->point[0][xi]);
                    mpq_set_d(tp[1], rq->point[1][xi]);
                    mpq_sub(tp[1], tp[1], tp[0]);
                    mpq_div(tp[1], tp[1], dx);
                    mpq_sub(tp[0], tp[0], x0);
                    mpq_div(tp[0], tp[0], dx);
                    qp_compose(comp, h, 4, tp, t);
                    mpq_set_d(u, rq->point[0][yi]);
                    mpq_set_d(v, rq->point[1][yi]);
                    mpq_sub(off[0], u, comp[0]);
                    mpq_sub(v, v, u);
                    mpq_sub(off[1], v, comp[1]);
                    mpq_neg(off[2], comp[2]);
                    mpq_neg(off[3], comp[3]);
                    /* e in t: e_in + (e_out - e_in)(t - t_in)/(1 - t_in) */
                    mpq_div(v, es[1], rest);
                    mpq_mul(u, v, t_in);
                    mpq_sub(u, es[0], u);
                    mpq_mul(wid[0], v, tp[0]);
                    mpq_add(wid[0], wid[0], u);
                    mpq_mul(wid[1], v, tp[1]);
                    out->tests += 2;
                    for (int s = 0; s < 2 && ok; ++s) {
                        for (int i = 0; i < 4; ++i) {
                            if (i < 2)
                                mpq_set(pol[i], wid[i]);
                            else
                                mpq_set_ui(pol[i], 0, 1);
                            if (s == 0)
                                mpq_sub(pol[i], pol[i], off[i]);
                            else
                                mpq_add(pol[i], pol[i], off[i]);
                        }
                        status = sign_unit_q(pol, 4, policy, &sg);
                        if (status != SPONG_EXACT_OK ||
                            !(sg.resolved && sg.sign == 1))
                            ok = 0;
                    }
                }
                if (ok) {
                    proved = 1;
                    mpq_add(u, hs[0], hs[1]);
                    mpq_add(u, u, hs[2]);
                    mpq_add(u, u, hs[3]);       /* y at the last vertex */
                    mpq_add(v, u, e_out);
                    out->upper[xi] = rq->v1[xi];
                    out->upper[yi] = q_nearest(v);
                    mpq_sub(v, u, e_out);
                    out->lower[xi] = rq->v1[xi];
                    out->lower[yi] = q_nearest(v);
                    mpq_add(v, es[0], es[0]);
                    out->entry_gap = q_nearest(v);
                    mpq_add(v, e_out, e_out);
                    out->exit_gap = q_nearest(v);
                    out->extended = mpq_sgn(t_in) != 0;
                    out->proved = 1;
                    mpq_set(width->e, e_out);
                    if (record != NULL) {
                        record->held = 1;
                        record->slope[0] = rq->slope[k][0];
                        record->slope[1] = rq->slope[k][1];
                        mpq_set(record->q[SPONG_GRAPH_T_IN], t_in);
                        mpq_set(record->q[SPONG_GRAPH_E_IN], es[0]);
                        mpq_set(record->q[SPONG_GRAPH_E_OUT], e_out);
                    }
                    {
                        int fs = graph_free(plan, xi, hs, xs, es, policy, out);
                        if (fs != SPONG_EXACT_OK && fs != SPONG_EXACT_INVALID_ARGUMENT)
                            status = fs;
                    }
                }
            }
        }
    }
    for (int i = 0; i < GRAPH_Q; ++i)
        mpq_clear(q[i]);
    out->status = status;
    return status;
}

/* ---- a box for the walls of a fan piece ---- */

/* The plan's polynomial as rationals, at least one coefficient. */
static mpq_t *plan_q(const zpoly *z, mpz_srcptr den, size_t *n) {
    size_t m = z->n > 0 ? z->n : 1;
    mpq_t *q = (mpq_t *)malloc(m * sizeof(mpq_t));
    if (q == NULL)
        return NULL;
    for (size_t i = 0; i < m; ++i) {
        mpq_init(q[i]);
        if (i < z->n) {
            mpq_set_num(q[i], z->c[i]);
            mpq_set_den(q[i], den);
            mpq_canonicalize(q[i]);
        }
    }
    *n = m;
    return q;
}

static mpq_t *q_array(size_t n) {
    mpq_t *q = (mpq_t *)malloc(n * sizeof(mpq_t));
    if (q != NULL)
        for (size_t i = 0; i < n; ++i)
            mpq_init(q[i]);
    return q;
}

static void q_array_free(mpq_t *q, size_t n) {
    if (q == NULL)
        return;
    for (size_t i = 0; i < n; ++i)
        mpq_clear(q[i]);
    free(q);
}

typedef struct {
    mpq_t *A, *B, *dA, *dB;     /* the model, rationals */
    size_t na, nb, nda, ndb, n; /* n: room of p and w */
    mpq_t *p, *w;
    mpq_t lin[2][2];            /* the a- and the b-interval as lo + width s */
    mpq_t lo[2], hi[2], c0, c1, x, y, t, u;
    const spong_fence_policy *policy;
    uint32_t tests;
} box_work;

static void box_clear(box_work *k) {
    q_array_free(k->A, k->na);
    q_array_free(k->B, k->nb);
    q_array_free(k->dA, k->nda);
    q_array_free(k->dB, k->ndb);
    q_array_free(k->p, k->n);
    q_array_free(k->w, k->n);
    for (int j = 0; j < 2; ++j)
        mpq_clears(k->lin[j][0], k->lin[j][1], k->lo[j], k->hi[j], (mpq_ptr)NULL);
    mpq_clears(k->c0, k->c1, k->x, k->y, k->t, k->u, (mpq_ptr)NULL);
}

/* Strict sign over the interval j of the m coefficients in k->p; 0: none. */
static int box_sign(box_work *k, size_t m, int j, int *sign) {
    spong_fence_sign s;
    qp_compose(k->w, k->p, m, k->lin[j], k->t);
    ++k->tests;
    int status = sign_unit_q(k->w, m, k->policy, &s);
    *sign = (status == SPONG_EXACT_OK && s.resolved) ? s.sign : 0;
    return status == SPONG_EXACT_WORK_LIMIT ? SPONG_EXACT_OK : status;
}

/* k->p = cp P - a Q, coefficient by coefficient; returns the count. */
static size_t box_combo(box_work *k, unsigned long cp, mpq_t *P, size_t np,
                        mpq_t *Q, size_t nq, mpq_srcptr a) {
    size_t m = np > nq ? np : nq;
    for (size_t i = 0; i < m; ++i) {
        mpq_set_ui(k->p[i], 0, 1);
        if (i < np) {
            mpq_set_ui(k->t, cp, 1);
            mpq_mul(k->p[i], P[i], k->t);
        }
        if (i < nq) {
            mpq_mul(k->t, Q[i], a);
            mpq_sub(k->p[i], k->p[i], k->t);
        }
    }
    return m;
}

/* One sign of cp P(b) - a Q(b) on the b-interval at both ends of the a-interval. */
static int box_component(box_work *k, unsigned long cp, mpq_t *P, size_t np,
                         mpq_t *Q, size_t nq, int *sign) {
    int s[2] = {0, 0};
    *sign = 0;
    for (int e = 0; e < 2; ++e) {
        size_t m = box_combo(k, cp, P, np, Q, nq, e == 0 ? k->lo[0] : k->hi[0]);
        int status = box_sign(k, m, 1, &s[e]);
        if (status != SPONG_EXACT_OK)
            return status;
        if (s[e] == 0)
            return SPONG_EXACT_OK;
    }
    if (s[0] == s[1])
        *sign = s[0];
    return SPONG_EXACT_OK;
}

/* r = a^2 A(b) - 2 a B(b). */
static void box_level(box_work *k, mpq_t r, const double pt[2]) {
    mpq_set_d(k->x, pt[0]);
    mpq_set_d(k->y, pt[1]);
    qp_eval(r, k->A, k->na, k->y);
    mpq_mul(r, r, k->x);
    qp_eval(k->t, k->B, k->nb, k->y);
    mpq_add(k->t, k->t, k->t);
    mpq_sub(r, r, k->t);
    mpq_mul(r, r, k->x);
}

int spong_fence_plan_box(const spong_fence_plan *plan,
                         const spong_box_request *rq, const double *arcs,
                         size_t count, const spong_fence_policy *policy,
                         spong_box_result *out) {
    if (out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    memset(out, 0, sizeof(*out));
    out->status = SPONG_EXACT_INVALID_ARGUMENT;
    if (plan == NULL || rq == NULL || (count > 0 && arcs == NULL) ||
        (rq->lateral != 0 && rq->lateral != 1))
        return out->status;
    for (int j = 0; j < 2; ++j)
        if (!isfinite(rq->lo[j]) || !isfinite(rq->hi[j]) ||
            !isfinite(rq->top[j][0]) || !isfinite(rq->top[j][1]) ||
            !isfinite(rq->bottom[j][0]) || !isfinite(rq->bottom[j][1]))
            return out->status;
    for (size_t i = 0; i < 8 * count; ++i)
        if (!isfinite(arcs[i]))
            return out->status;
    out->status = SPONG_EXACT_OK;
    if (!(rq->lo[0] < rq->hi[0] && rq->lo[1] < rq->hi[1]))
        return SPONG_EXACT_OK;

    box_work k;
    memset(&k, 0, sizeof(k));
    k.policy = policy;
    k.A = plan_q(&plan->a, plan->den_a, &k.na);
    k.B = plan_q(&plan->b, plan->den_b, &k.nb);
    k.dA = plan_q(&plan->da, plan->den_a, &k.nda);
    k.dB = plan_q(&plan->db, plan->den_b, &k.ndb);
    k.n = 3;
    if (k.na > k.n) k.n = k.na;
    if (k.nb > k.n) k.n = k.nb;
    k.p = q_array(k.n);
    k.w = q_array(k.n);
    for (int j = 0; j < 2; ++j)
        mpq_inits(k.lin[j][0], k.lin[j][1], k.lo[j], k.hi[j], (mpq_ptr)NULL);
    mpq_inits(k.c0, k.c1, k.x, k.y, k.t, k.u, (mpq_ptr)NULL);
    int status = SPONG_EXACT_OK;
    if (k.A == NULL || k.B == NULL || k.dA == NULL || k.dB == NULL ||
        k.p == NULL || k.w == NULL) {
        if (k.A == NULL) k.na = 0;
        if (k.B == NULL) k.nb = 0;
        if (k.dA == NULL) k.nda = 0;
        if (k.dB == NULL) k.ndb = 0;
        status = SPONG_EXACT_ALLOCATION_FAILURE;
        goto done;
    }
    for (int j = 0; j < 2; ++j) {
        mpq_set_d(k.lo[j], rq->lo[j]);
        mpq_set_d(k.hi[j], rq->hi[j]);
        mpq_set(k.lin[j][0], k.lo[j]);
        mpq_sub(k.lin[j][1], k.hi[j], k.lo[j]);
    }

    /* the two components of F on the box */
    int sa = 0, sb = 0;
    const int travel_b = rq->lateral == 0;
    for (int pass = 0; pass < 2 && status == SPONG_EXACT_OK; ++pass) {
        const int want_b = pass == 0 ? travel_b : !travel_b;
        if (want_b) {
            const int side = mpq_sgn(k.lo[0]) > 0 ? 1 : mpq_sgn(k.hi[0]) < 0 ? -1 : 0;
            if (side != 0) {
                status = box_component(&k, 2, k.dB, k.ndb, k.dA, k.nda, &sb);
                sb *= side;
            }
        } else {
            status = box_component(&k, 1, k.B, k.nb, k.A, k.na, &sa);
        }
        if (pass == 0 && (travel_b ? sb : sa) == 0)
            goto done;                      /* no travel sign: not proved */
    }
    if (status != SPONG_EXACT_OK)
        goto done;
    out->sign = travel_b ? sb : sa;
    out->lateral_sign = travel_b ? sa : sb;

    /* the levels */
    box_level(&k, k.c0, rq->top[0]);
    box_level(&k, k.u, rq->top[1]);
    out->top_order = mpq_cmp(k.c0, k.u);
    out->top_order = out->top_order > 0 ? 1 : out->top_order < 0 ? -1 : 0;
    if ((out->top_order < 0) == (rq->top_highest != 0))
        mpq_set(k.c0, k.u);
    box_level(&k, k.c1, rq->bottom[0]);
    box_level(&k, k.u, rq->bottom[1]);
    if (mpq_cmp(k.u, k.c1) > 0)
        mpq_set(k.c1, k.u);
    if (mpq_cmp(k.c1, k.c0) >= 0)
        goto done;

    /* the two travel edges */
    for (int e = 0; e < 2 && status == SPONG_EXACT_OK; ++e) {
        const int tr = travel_b ? 1 : 0;
        /* e = 0: the edge entered, loss above c0; e = 1: the other, below c1 */
        mpq_srcptr at = ((out->sign > 0) == (e == 0)) ? k.lo[tr] : k.hi[tr];
        mpq_srcptr c = e == 0 ? k.c0 : k.c1;
        size_t m;
        if (travel_b) {                     /* a quadratic in a at b = at */
            mpq_neg(k.p[0], c);
            qp_eval(k.p[1], k.B, k.nb, at);
            mpq_add(k.p[1], k.p[1], k.p[1]);
            mpq_neg(k.p[1], k.p[1]);
            qp_eval(k.p[2], k.A, k.na, at);
            m = 3;
        } else {                            /* a polynomial in b at a = at */
            m = k.na > k.nb ? k.na : k.nb;
            mpq_mul(k.x, at, at);
            mpq_add(k.y, at, at);
            for (size_t i = 0; i < m; ++i) {
                mpq_set_ui(k.p[i], 0, 1);
                if (i < k.na)
                    mpq_mul(k.p[i], k.A[i], k.x);
                if (i < k.nb) {
                    mpq_mul(k.u, k.B[i], k.y);
                    mpq_sub(k.p[i], k.p[i], k.u);
                }
            }
            mpq_sub(k.p[0], k.p[0], c);
        }
        int s = 0;
        status = box_sign(&k, m, travel_b ? 0 : 1, &s);
        if (status != SPONG_EXACT_OK || s != (e == 0 ? 1 : -1))
            goto done;
    }

    /* the arcs, by their Bezier points */
    mpq_set_ui(k.u, 1, 3);
    for (size_t i = 0; i < count; ++i) {
        const double *arc = arcs + 8 * i;
        for (int j = 0; j < 2; ++j)
            for (int c = 0; c < 4; ++c) {
                mpq_set_d(k.x, arc[(c < 2 ? 0 : 4) + j]);
                if (c == 1 || c == 2) {
                    mpq_set_d(k.y, arc[(c == 1 ? 2 : 6) + j]);
                    mpq_mul(k.y, k.y, k.u);
                    if (c == 1)
                        mpq_add(k.x, k.x, k.y);
                    else
                        mpq_sub(k.x, k.x, k.y);
                }
                if (mpq_cmp(k.x, k.lo[j]) <= 0 || mpq_cmp(k.x, k.hi[j]) >= 0)
                    goto done;
            }
    }
    out->proved = 1;
done:
    out->tests = k.tests;
    out->status = status;
    box_clear(&k);
    return status;
}

/* ---- a fan piece read with straight rungs ---- */

typedef struct {
    mpq_t c[2][4];   /* a and b along the arc, ascending coefficients */
    mpq_t z[2][4];   /* its Bezier points */
    int seg;         /* 0: a wall arc; 1: the entry segment; 2: the exit segment */
} straight_arc;

static straight_arc *sa_array(size_t n) {
    straight_arc *x = (straight_arc *)malloc(n * sizeof(straight_arc));
    if (x != NULL)
        for (size_t i = 0; i < n; ++i) {
            for (int j = 0; j < 2; ++j)
                for (int m = 0; m < 4; ++m)
                    mpq_inits(x[i].c[j][m], x[i].z[j][m], (mpq_ptr)NULL);
            x[i].seg = 0;
        }
    return x;
}

static void sa_array_free(straight_arc *x, size_t n) {
    if (x == NULL)
        return;
    for (size_t i = 0; i < n; ++i)
        for (int j = 0; j < 2; ++j)
            for (int m = 0; m < 4; ++m)
                mpq_clears(x[i].c[j][m], x[i].z[j][m], (mpq_ptr)NULL);
    free(x);
}

/* The Hermite arc of eight doubles (p0, m0, p1, m1). */
static void sa_hermite(straight_arc *x, const double *arc, mpq_t t, mpq_t u) {
    mpq_set_ui(u, 1, 3);
    for (int j = 0; j < 2; ++j) {
        mpq_t *c = x->c[j], *z = x->z[j];
        mpq_set_d(c[0], arc[j]);
        mpq_set_d(c[1], arc[2 + j]);
        mpq_set_d(z[3], arc[4 + j]);
        mpq_set_d(t, arc[6 + j]);              /* m1 */
        mpq_set(z[0], c[0]);
        mpq_mul(z[1], c[1], u);
        mpq_add(z[1], z[1], c[0]);
        mpq_mul(z[2], t, u);
        mpq_sub(z[2], z[3], z[2]);
        /* 2 (p0 - p1) + m0 + m1 */
        mpq_sub(c[3], c[0], z[3]);
        mpq_add(c[3], c[3], c[3]);
        mpq_add(c[3], c[3], c[1]);
        mpq_add(c[3], c[3], t);
        /* 3 (p1 - p0) - 2 m0 - m1 = p1 - p0 - m0 - c3 */
        mpq_sub(c[2], z[3], c[0]);
        mpq_sub(c[2], c[2], c[1]);
        mpq_sub(c[2], c[2], c[3]);
    }
    x->seg = 0;
}

/* The straight segment from the point p to the point q. */
static void sa_segment(straight_arc *x, mpq_t p[2], mpq_t q[2], int seg, mpq_t t) {
    mpq_set_ui(t, 1, 3);
    for (int j = 0; j < 2; ++j) {
        mpq_t *c = x->c[j], *z = x->z[j];
        mpq_set(c[0], p[j]);
        mpq_sub(c[1], q[j], p[j]);
        mpq_set_ui(c[2], 0, 1);
        mpq_set_ui(c[3], 0, 1);
        mpq_set(z[0], c[0]);
        mpq_mul(z[1], c[1], t);
        mpq_add(z[2], z[1], z[1]);
        mpq_add(z[1], z[1], c[0]);
        mpq_add(z[2], z[2], c[0]);
        mpq_add(z[3], c[0], c[1]);
    }
    x->seg = seg;
}

int spong_fence_plan_straight(const spong_fence_plan *plan, int32_t lateral,
                              const double *right, size_t nright,
                              const double *left, size_t nleft,
                              const spong_fence_policy *policy,
                              spong_straight_result *out) {
    if (out == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    memset(out, 0, sizeof(*out));
    out->status = SPONG_EXACT_INVALID_ARGUMENT;
    if (plan == NULL || right == NULL || left == NULL || nright == 0 ||
        nleft == 0 || (lateral != 0 && lateral != 1))
        return out->status;
    for (size_t i = 0; i < 8 * nright; ++i)
        if (!isfinite(right[i]))
            return out->status;
    for (size_t i = 0; i < 8 * nleft; ++i)
        if (!isfinite(left[i]))
            return out->status;
    out->status = SPONG_EXACT_OK;

    const int la = lateral, tr = 1 - lateral;   /* 0: a, 1: b */
    const size_t count[2] = {nright, nleft};
    straight_arc *W[2] = {sa_array(nright + 2), sa_array(nleft + 2)};
    mpq_t *h = q_array(4);
    box_work k;
    memset(&k, 0, sizeof(k));
    k.policy = policy;
    k.A = plan_q(&plan->a, plan->den_a, &k.na);
    k.B = plan_q(&plan->b, plan->den_b, &k.nb);
    k.dA = plan_q(&plan->da, plan->den_a, &k.nda);
    k.dB = plan_q(&plan->db, plan->den_b, &k.ndb);
    k.n = 3;
    if (k.na > k.n) k.n = k.na;
    if (k.nb > k.n) k.n = k.nb;
    k.p = q_array(k.n);
    k.w = q_array(k.n);
    for (int j = 0; j < 2; ++j)
        mpq_inits(k.lin[j][0], k.lin[j][1], k.lo[j], k.hi[j], (mpq_ptr)NULL);
    mpq_inits(k.c0, k.c1, k.x, k.y, k.t, k.u, (mpq_ptr)NULL);
    int status = SPONG_EXACT_OK;
    uint32_t tests = 0;
    if (W[0] == NULL || W[1] == NULL || h == NULL || k.A == NULL ||
        k.B == NULL || k.dA == NULL || k.dB == NULL || k.p == NULL ||
        k.w == NULL) {
        if (k.A == NULL) k.na = 0;
        if (k.B == NULL) k.nb = 0;
        if (k.dA == NULL) k.nda = 0;
        if (k.dB == NULL) k.ndb = 0;
        status = SPONG_EXACT_ALLOCATION_FAILURE;
        goto done;
    }

    /* the arcs, and the travel coordinate along each */
    int sg = 0;
    for (int w = 0; w < 2; ++w)
        for (size_t i = 0; i < count[w]; ++i) {
            straight_arc *x = &W[w][1 + i];
            spong_fence_sign s;
            sa_hermite(x, (w == 0 ? right : left) + 8 * i, k.t, k.u);
            mpq_set(h[0], x->c[tr][1]);
            mpq_add(h[1], x->c[tr][2], x->c[tr][2]);
            mpq_set_ui(k.t, 3, 1);
            mpq_mul(h[2], x->c[tr][3], k.t);
            ++tests;
            status = sign_unit_q(h, 3, policy, &s);
            if (status == SPONG_EXACT_WORK_LIMIT)
                status = SPONG_EXACT_OK, s.resolved = 0;
            if (status != SPONG_EXACT_OK)
                goto done;
            if (!s.resolved || s.sign == 0 || (sg != 0 && s.sign != sg))
                goto done;
            sg = s.sign;
        }

    /* the entry segment in front of the wall that starts later, the exit
       segment behind the wall that ends first */
    size_t first[2] = {1, 1}, last[2] = {nright, nleft};
    {
        straight_arc *r0 = &W[0][1], *l0 = &W[1][1];
        straight_arc *re = &W[0][nright], *le = &W[1][nleft];
        mpq_t p[2], q[2];
        int c = sg * mpq_cmp(r0->c[tr][0], l0->c[tr][0]);
        int e = sg * mpq_cmp(re->z[tr][3], le->z[tr][3]);
        if (c == 0 || e == 0)
            goto done;                      /* a rung along the travel line */
        const int ws = c < 0 ? 1 : 0;       /* the wall that starts later */
        const int we = e < 0 ? 0 : 1;       /* the wall that ends first */
        for (int j = 0; j < 2; ++j) {
            mpq_inits(p[j], q[j], (mpq_ptr)NULL);
            mpq_set(p[j], (ws == 1 ? r0 : l0)->c[j][0]);
            mpq_set(q[j], (ws == 1 ? l0 : r0)->c[j][0]);
        }
        sa_segment(&W[ws][0], p, q, 1, k.t);
        first[ws] = 0;
        for (int j = 0; j < 2; ++j) {
            mpq_set(p[j], (we == 0 ? re : le)->z[j][3]);
            mpq_set(q[j], (we == 0 ? le : re)->z[j][3]);
        }
        sa_segment(&W[we][count[we] + 1], p, q, 2, k.t);
        last[we] = count[we] + 1;
        for (int j = 0; j < 2; ++j)
            mpq_clears(p[j], q[j], (mpq_ptr)NULL);

        /* the entry segment is crossed as the wall it stands for */
        spong_fence_sign s;
        straight_arc *S = &W[ws][0];
        ++tests;
        status = arc_cross_q(plan, S->c[0], 2, S->c[1], 2, policy, &s);
        if (status == SPONG_EXACT_WORK_LIMIT)
            status = SPONG_EXACT_OK, s.resolved = 0;
        if (status != SPONG_EXACT_OK)
            goto done;
        if (!s.resolved || s.sign != (ws == 0 ? 1 : -1))
            goto done;
        mpq_set(k.c0, S->c[tr][0]);         /* the travel coordinate so far */
    }

    /* the bands */
    const int rh = sg * (la == 0 ? 1 : -1) > 0;   /* the right wall is the higher */
    size_t i[2] = {first[0], first[1]};
    while (i[0] <= last[0] && i[1] <= last[1]) {
        straight_arc *x[2] = {&W[0][i[0]], &W[1][i[1]]};
        const int c = sg * mpq_cmp(x[0]->z[tr][3], x[1]->z[tr][3]);
        mpq_srcptr e = c <= 0 ? x[0]->z[tr][3] : x[1]->z[tr][3];
        if (sg * mpq_cmp(k.c0, e) >= 0)
            goto done;                      /* a stretch of no length */
        ++out->bands;
        /* its box */
        for (int j = 0; j < 2; ++j) {
            mpq_set(k.lo[j], x[0]->z[j][0]);
            mpq_set(k.hi[j], x[0]->z[j][0]);
            for (int w = 0; w < 2; ++w)
                for (int m = 0; m < 4; ++m) {
                    if (mpq_cmp(x[w]->z[j][m], k.lo[j]) < 0)
                        mpq_set(k.lo[j], x[w]->z[j][m]);
                    if (mpq_cmp(x[w]->z[j][m], k.hi[j]) > 0)
                        mpq_set(k.hi[j], x[w]->z[j][m]);
                }
            mpq_sub(k.lin[j][1], k.hi[j], k.lo[j]);      /* the side, for now */
        }
        mpq_set(k.x, mpq_cmp(k.lin[0][1], k.lin[1][1]) > 0 ? k.lin[0][1] : k.lin[1][1]);
        if (mpq_sgn(k.x) <= 0)
            goto done;
        mpq_set_ui(k.t, 1, 64);
        mpq_mul(k.x, k.x, k.t);
        mpq_set_ui(k.t, 1, 8);
        for (int j = 0; j < 2; ++j) {
            mpq_mul(k.y, k.lin[j][1], k.t);
            mpq_add(k.y, k.y, k.x);
            mpq_sub(k.lo[j], k.lo[j], k.y);
            mpq_add(k.hi[j], k.hi[j], k.y);
            mpq_set(k.lin[j][0], k.lo[j]);
            mpq_sub(k.lin[j][1], k.hi[j], k.lo[j]);
        }
        /* the travel component of F on it */
        int s = 0;
        if (tr == 1) {
            const int side = mpq_sgn(k.lo[0]) > 0 ? 1 : mpq_sgn(k.hi[0]) < 0 ? -1 : 0;
            if (side == 0)
                goto done;
            status = box_component(&k, 2, k.dB, k.ndb, k.dA, k.nda, &s);
            s *= side;
        } else {
            status = box_component(&k, 1, k.B, k.nb, k.A, k.na, &s);
        }
        if (status != SPONG_EXACT_OK || s != sg)
            goto done;
        /* the arc opposite the entry segment, on its own side of the line */
        for (int w = 0; w < 2; ++w)
            if (x[w]->seg == 1) {
                const straight_arc *S = x[w], *o = x[1 - w];
                spong_fence_sign r;
                for (int m = 0; m < 4; ++m) {
                    mpq_mul(h[m], S->c[tr][1], o->c[la][m]);
                    mpq_mul(k.y, S->c[la][1], o->c[tr][m]);
                    mpq_sub(h[m], h[m], k.y);
                }
                mpq_mul(k.y, S->c[tr][1], S->c[la][0]);
                mpq_sub(h[0], h[0], k.y);
                mpq_mul(k.y, S->c[la][1], S->c[tr][0]);
                mpq_add(h[0], h[0], k.y);
                /* the segment is the higher fence when the wall it stands
                   for is: then the other arc is below it, -sg h >= 0 */
                const int want = ((w == 0) == rh) ? -sg : sg;
                ++tests;
                status = mpq_sgn(h[0]) == 0 ? sign_unit_q(h + 1, 3, policy, &r)
                                            : sign_unit_q(h, 4, policy, &r);
                if (status == SPONG_EXACT_WORK_LIMIT)
                    status = SPONG_EXACT_OK, r.resolved = 0;
                if (status != SPONG_EXACT_OK)
                    goto done;
                if (!r.resolved || r.sign != want)
                    goto done;
            }
        mpq_set(k.c0, e);
        if (c <= 0)
            ++i[0];
        if (c >= 0)
            ++i[1];
    }
    if (i[0] != last[0] + 1 || i[1] != last[1] + 1)
        goto done;                          /* the walls do not end together */
    out->proved = 1;
    out->sign = sg;
done:
    out->tests = tests + k.tests;
    out->status = status;
    sa_array_free(W[0], nright + 2);
    sa_array_free(W[1], nleft + 2);
    q_array_free(h, h == NULL ? 0 : 4);
    box_clear(&k);
    return status;
}

/* ---- no critical point over an interval of b ---- */

int spong_fence_plan_free(const spong_fence_plan *plan, double lo, double hi,
                          const spong_fence_policy *policy, int32_t *sign) {
    if (sign == NULL)
        return SPONG_EXACT_INVALID_ARGUMENT;
    *sign = 0;
    if (plan == NULL || !isfinite(lo) || !isfinite(hi))
        return SPONG_EXACT_INVALID_ARGUMENT;
    if (!(lo < hi))
        return SPONG_EXACT_OK;
    size_t na = 0, nb = 0, nda = 0, ndb = 0;
    mpq_t *A = plan_q(&plan->a, plan->den_a, &na);
    mpq_t *B = plan_q(&plan->b, plan->den_b, &nb);
    mpq_t *dA = plan_q(&plan->da, plan->den_a, &nda);
    mpq_t *dB = plan_q(&plan->db, plan->den_b, &ndb);
    size_t nn = nda + nb > ndb + na ? nda + nb - 1 : ndb + na - 1;
    size_t np = nb + nn - 1;
    mpq_t *N = q_array(nn), *P = q_array(np), *W = q_array(np);
    int status = SPONG_EXACT_OK;
    if (A == NULL || B == NULL || dA == NULL || dB == NULL || N == NULL ||
        P == NULL || W == NULL) {
        status = SPONG_EXACT_ALLOCATION_FAILURE;
    } else {
        mpq_t lin[2], t, two;
        mpq_inits(lin[0], lin[1], t, two, (mpq_ptr)NULL);
        mpq_set_ui(two, 2, 1);
        for (size_t i = 0; i < nda; ++i)        /* N = A'B - 2 B'A */
            for (size_t j = 0; j < nb; ++j) {
                mpq_mul(t, dA[i], B[j]);
                mpq_add(N[i + j], N[i + j], t);
            }
        for (size_t i = 0; i < ndb; ++i)
            for (size_t j = 0; j < na; ++j) {
                mpq_mul(t, dB[i], A[j]);
                mpq_mul(t, t, two);
                mpq_sub(N[i + j], N[i + j], t);
            }
        for (size_t i = 0; i < nb; ++i)         /* P = B N */
            for (size_t j = 0; j < nn; ++j) {
                mpq_mul(t, B[i], N[j]);
                mpq_add(P[i + j], P[i + j], t);
            }
        mpq_set_d(lin[0], lo);
        mpq_set_d(lin[1], hi);
        mpq_sub(lin[1], lin[1], lin[0]);
        qp_compose(W, P, np, lin, t);
        spong_fence_sign s;
        status = sign_unit_q(W, np, policy, &s);
        if (status == SPONG_EXACT_OK && s.resolved)
            *sign = s.sign;
        if (status == SPONG_EXACT_WORK_LIMIT)
            status = SPONG_EXACT_OK;
        mpq_clears(lin[0], lin[1], t, two, (mpq_ptr)NULL);
    }
    q_array_free(A, A ? na : 0);
    q_array_free(B, B ? nb : 0);
    q_array_free(dA, dA ? nda : 0);
    q_array_free(dB, dB ? ndb : 0);
    q_array_free(N, nn);
    q_array_free(P, np);
    q_array_free(W, np);
    return status;
}
