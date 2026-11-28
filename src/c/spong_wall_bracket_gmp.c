/* Exact dyadic launch fences and Taylor transport for a rheostat bracket. */
#include "spong/spong_wall_bracket.h"

#include <gmp.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum {
    BITS = 176, BLOCK_SIZE = 256, TAYLOR_ORDER = 16,
    UNIFORM_LAUNCH_ORDER = 5, ENDPOINT_LAUNCH_ORDER = 12
};
typedef struct { mpz_t lo, hi; } Interval;
typedef struct block {
    struct block *next;
    size_t initialized;
    Interval values[BLOCK_SIZE];
} Block;
typedef struct coefficients {
    struct coefficients *previous;
    const Interval *values[];
} Coefficients;
typedef struct {
    Block *first, *block;
    size_t used;
    Coefficients *coefficients;
    Interval zero, failed_value;
    mpz_t tmp[4];
    const char *error;
} Workspace;
typedef struct { Block *block; size_t used; Coefficients *coefficients; } Mark;
typedef struct { size_t count; const Interval **values; } Poly;
typedef struct { mpz_t state, forcing; } Bounds;

static void interval_init(Interval *x) { mpz_inits(x->lo, x->hi, NULL); }
static void interval_clear(Interval *x) { mpz_clears(x->lo, x->hi, NULL); }
static void interval_set(Interval *out, const Interval *x) {
    mpz_set(out->lo, x->lo);
    mpz_set(out->hi, x->hi);
}

static Mark mark(const Workspace *w) {
    return (Mark){w->block, w->used, w->coefficients};
}

static void rewind_workspace(Workspace *w, Mark m) {
    while (w->coefficients != m.coefficients) {
        Coefficients *old = w->coefficients;
        w->coefficients = old->previous;
        free(old);
    }
    w->block = m.block;
    w->used = m.used;
}

static void workspace_init(Workspace *w) {
    memset(w, 0, sizeof(*w));
    interval_init(&w->zero);
    interval_init(&w->failed_value);
    for (size_t i = 0; i < 4; ++i)
        mpz_init(w->tmp[i]);
}

static void workspace_clear(Workspace *w) {
    rewind_workspace(w, (Mark){0});
    for (Block *block = w->first; block;) {
        Block *next = block->next;
        for (size_t i = 0; i < block->initialized; ++i)
            interval_clear(&block->values[i]);
        free(block);
        block = next;
    }
    interval_clear(&w->zero);
    interval_clear(&w->failed_value);
    for (size_t i = 0; i < 4; ++i)
        mpz_clear(w->tmp[i]);
}

static Interval *take(Workspace *w) {
    if (w->error)
        return &w->failed_value;
    if (!w->block || w->used == BLOCK_SIZE) {
        Block **next = w->block ? &w->block->next : &w->first;
        if (!*next)
            *next = calloc(1, sizeof(**next));
        if (!*next) {
            w->error = "could not allocate wall interval workspace";
            return &w->failed_value;
        }
        w->block = *next;
        w->used = 0;
    }
    Interval *value = &w->block->values[w->used++];
    if (w->used > w->block->initialized) {
        interval_init(value);
        w->block->initialized = w->used;
    }
    return value;
}

static Poly polynomial(Workspace *w, size_t count) {
    if (w->error || !count)
        return (Poly){0};
    if (count > (SIZE_MAX - sizeof(Coefficients)) / sizeof(Interval *)) {
        w->error = "wall polynomial is too large";
        return (Poly){0};
    }
    Coefficients *p = malloc(sizeof(*p) + count * sizeof(p->values[0]));
    if (!p) {
        w->error = "could not allocate wall polynomial";
        return (Poly){0};
    }
    p->previous = w->coefficients;
    w->coefficients = p;
    return (Poly){count, p->values};
}

static mpz_srcptr zmin(mpz_srcptr a, mpz_srcptr b) { return mpz_cmp(a, b) <= 0 ? a : b; }
static mpz_srcptr zmax(mpz_srcptr a, mpz_srcptr b) { return mpz_cmp(a, b) >= 0 ? a : b; }

static const Interval *integer(Workspace *w, long n) {
    Interval *z = take(w);
    mpz_set_si(z->lo, n);
    mpz_mul_2exp(z->lo, z->lo, BITS);
    mpz_set(z->hi, z->lo);
    return z;
}

static const Interval *dyadic(Workspace *w, long n, unsigned int shift) {
    Interval *z = take(w);
    mpz_set_si(z->lo, n);
    mpz_mul_2exp(z->lo, z->lo, BITS - shift);
    mpz_set(z->hi, z->lo);
    return z;
}

static const Interval *raw(Workspace *w, mpz_srcptr lo, mpz_srcptr hi) {
    Interval *z = take(w);
    mpz_set(z->lo, lo);
    mpz_set(z->hi, hi);
    return z;
}

static const Interval *add(Workspace *w, const Interval *x, const Interval *y) {
    Interval *z = take(w);
    mpz_add(z->lo, x->lo, y->lo);
    mpz_add(z->hi, x->hi, y->hi);
    return z;
}

static const Interval *sub(Workspace *w, const Interval *x, const Interval *y) {
    Interval *z = take(w);
    mpz_sub(z->lo, x->lo, y->hi);
    mpz_sub(z->hi, x->hi, y->lo);
    return z;
}

static const Interval *scale(Workspace *w, const Interval *x, long n) {
    Interval *z = take(w);
    mpz_mul_si(z->lo, n < 0 ? x->hi : x->lo, n);
    mpz_mul_si(z->hi, n < 0 ? x->lo : x->hi, n);
    return z;
}

static const Interval *mul(Workspace *w, const Interval *x, const Interval *y) {
    Interval *z = take(w);
    mpz_mul(w->tmp[0], x->lo, y->lo);
    mpz_mul(w->tmp[1], x->lo, y->hi);
    mpz_mul(w->tmp[2], x->hi, y->lo);
    mpz_mul(w->tmp[3], x->hi, y->hi);
    mpz_srcptr lo = zmin(zmin(w->tmp[0], w->tmp[1]), zmin(w->tmp[2], w->tmp[3]));
    mpz_srcptr hi = zmax(zmax(w->tmp[0], w->tmp[1]), zmax(w->tmp[2], w->tmp[3]));
    mpz_fdiv_q_2exp(z->lo, lo, BITS);
    mpz_cdiv_q_2exp(z->hi, hi, BITS);
    return z;
}

static const Interval *divide(Workspace *w, const Interval *x, const Interval *y) {
    if (mpz_sgn(y->lo) <= 0 && mpz_sgn(y->hi) >= 0) {
        if (!w->error)
            w->error = "interval divisor contains zero";
        return &w->zero;
    }
    Interval *z = take(w);
    mpz_srcptr n[] = {x->lo, x->hi}, d[] = {y->lo, y->hi};
    for (size_t i = 0; i < 2; ++i) {
        mpz_mul_2exp(w->tmp[0], n[i], BITS);
        for (size_t j = 0; j < 2; ++j) {
            mpz_fdiv_q(w->tmp[1], w->tmp[0], d[j]);
            mpz_cdiv_q(w->tmp[2], w->tmp[0], d[j]);
            if ((i == 0 && j == 0) || mpz_cmp(w->tmp[1], z->lo) < 0)
                mpz_set(z->lo, w->tmp[1]);
            if ((i == 0 && j == 0) || mpz_cmp(w->tmp[2], z->hi) > 0)
                mpz_set(z->hi, w->tmp[2]);
        }
    }
    return z;
}

static const Interval *divide_ui(Workspace *w, const Interval *x, unsigned long n) {
    Interval *z = take(w);
    mpz_fdiv_q_ui(z->lo, x->lo, n);
    mpz_cdiv_q_ui(z->hi, x->hi, n);
    return z;
}

static const Interval *square_root(Workspace *w, const Interval *x) {
    if (mpz_sgn(x->lo) < 0) {
        if (!w->error)
            w->error = "negative interval square root";
        return &w->zero;
    }
    Interval *z = take(w);
    mpz_mul_2exp(w->tmp[0], x->lo, BITS);
    mpz_sqrt(z->lo, w->tmp[0]);
    mpz_mul_2exp(w->tmp[0], x->hi, BITS);
    mpz_sqrtrem(z->hi, w->tmp[1], w->tmp[0]);
    if (mpz_sgn(w->tmp[1]))
        mpz_add_ui(z->hi, z->hi, 1);
    return z;
}

static const Interval *midpoint(Workspace *w, const Interval *x) {
    Interval *z = take(w);
    mpz_add(z->lo, x->lo, x->hi);
    mpz_fdiv_q_2exp(z->lo, z->lo, 1);
    mpz_set(z->hi, z->lo);
    return z;
}

static const Interval *radius(Workspace *w, const Interval *x) {
    const Interval *mid = midpoint(w, x);
    mpz_sub(w->tmp[0], mid->lo, x->lo);
    mpz_sub(w->tmp[1], x->hi, mid->lo);
    mpz_srcptr max = zmax(w->tmp[0], w->tmp[1]);
    return raw(w, max, max);
}

static const Interval *abs_upper(Workspace *w, const Interval *x) {
    mpz_abs(w->tmp[0], x->lo);
    mpz_abs(w->tmp[1], x->hi);
    mpz_srcptr max = zmax(w->tmp[0], w->tmp[1]);
    return raw(w, max, max);
}

static const Interval *widen(Workspace *w, const Interval *x, const Interval *r) {
    Interval *z = take(w);
    mpz_sub(z->lo, x->lo, r->hi);
    mpz_add(z->hi, x->hi, r->hi);
    return z;
}

static const Interval *hull(Workspace *w, const Interval *x, const Interval *y) {
    return raw(w, zmin(x->lo, y->lo), zmax(x->hi, y->hi));
}

static int interior(const Interval *x, const Interval *y) {
    return mpz_cmp(y->lo, x->lo) < 0 && mpz_cmp(x->hi, y->hi) < 0;
}

static int parse_rational(mpq_t q, const spong_rational_input *value) {
    if (!value->numerator || !value->denominator
        || mpz_set_str(mpq_numref(q), value->numerator, 10)
        || mpz_set_str(mpq_denref(q), value->denominator, 10)
        || mpz_sgn(mpq_denref(q)) <= 0)
        return 0;
    mpq_canonicalize(q);
    return 1;
}

static const Interval *rational_bounds(Workspace *w, const mpq_t lo, const mpq_t hi) {
    Interval *z = take(w);
    mpz_mul_2exp(w->tmp[0], mpq_numref(lo), BITS);
    mpz_fdiv_q(z->lo, w->tmp[0], mpq_denref(lo));
    mpz_mul_2exp(w->tmp[0], mpq_numref(hi), BITS);
    mpz_cdiv_q(z->hi, w->tmp[0], mpq_denref(hi));
    return z;
}

static const Interval *input_interval(Workspace *w, const spong_rational_input *lo,
                                      const spong_rational_input *hi) {
    mpq_t a, b;
    mpq_inits(a, b, NULL);
    const Interval *z = &w->zero;
    if (parse_rational(a, lo) && parse_rational(b, hi) && mpq_cmp(a, b) <= 0)
        z = rational_bounds(w, a, b);
    else if (!w->error)
        w->error = "invalid wall rational interval";
    mpq_clears(a, b, NULL);
    return z;
}

static Poly input_poly(Workspace *w, const spong_rational_input *p, size_t n) {
    Poly z = polynomial(w, n);
    for (size_t i = 0; i < z.count; ++i)
        z.values[i] = input_interval(w, p + i, p + i);
    return z;
}

static const Interval *coefficient(const Workspace *w, Poly p, size_t i) {
    return i < p.count ? p.values[i] : &w->zero;
}

static const Interval *evaluate(Workspace *w, Poly p, const Interval *x) {
    const Interval *v = &w->zero;
    for (size_t i = p.count; i-- > 0;)
        v = add(w, p.values[i], mul(w, x, v));
    return v;
}

static Poly shift(Workspace *w, Poly p, const Interval *x) {
    Poly z = polynomial(w, p.count);
    for (size_t n = 0; n < z.count; ++n) {
        memmove(z.values + 1, z.values, n * sizeof(z.values[0]));
        z.values[0] = p.values[p.count - n - 1];
        for (size_t i = 0; i < n; ++i)
            z.values[i] = add(w, z.values[i], mul(w, x, z.values[i + 1]));
    }
    return z;
}

static Poly derivative(Workspace *w, Poly p) {
    Poly z = polynomial(w, p.count ? p.count - 1 : 0);
    for (size_t i = 0; i < z.count; ++i)
        z.values[i] = scale(w, p.values[i + 1], (long)(i + 1));
    return z;
}

static Poly scale_poly(Workspace *w, Poly p, const Interval *factor) {
    Poly z = polynomial(w, p.count);
    for (size_t i = 0; i < z.count; ++i)
        z.values[i] = mul(w, p.values[i], factor);
    return z;
}

static Poly scale_poly_si(Workspace *w, Poly p, long factor) {
    Poly z = polynomial(w, p.count);
    for (size_t i = 0; i < z.count; ++i)
        z.values[i] = scale(w, p.values[i], factor);
    return z;
}

static Poly add_poly(Workspace *w, Poly p, Poly q) {
    Poly z = polynomial(w, p.count > q.count ? p.count : q.count);
    for (size_t i = 0; i < z.count; ++i)
        z.values[i] = add(w, coefficient(w, p, i), coefficient(w, q, i));
    return z;
}

static Poly mul_poly(Workspace *w, Poly p, Poly q) {
    if (!p.count || !q.count)
        return (Poly){0};
    Poly z = polynomial(w, p.count + q.count - 1);
    if (!z.count)
        return z;
    for (size_t i = 0; i < z.count; ++i)
        z.values[i] = &w->zero;
    for (size_t i = 0; i < p.count; ++i)
        for (size_t j = 0; j < q.count; ++j)
            z.values[i+j] = add(w, z.values[i+j], mul(w, p.values[i], q.values[j]));
    return z;
}

static Poly without_constant(Poly p) {
    return p.count ? (Poly){p.count - 1, p.values + 1} : p;
}

static Poly orient_poly(Workspace *w, Poly p, int direction) {
    Poly z = polynomial(w, p.count);
    for (size_t i = 0; i < z.count; ++i)
        z.values[i] = i % 2 ? scale(w, p.values[i], direction) : p.values[i];
    return z;
}

/* Divide F and G by b-b_saddle using the stationary equations. The
 * resulting polynomials are evaluated in distance from the saddle. */
static void local_field(Workspace *w, Poly A, Poly B, const Interval *x, int direction,
                        Poly slope, Poly *f, Poly *g) {
    Poly a = orient_poly(w, A, direction), b = orient_poly(w, B, direction);
    Poly ap = scale_poly_si(w, derivative(w, a), direction);
    Poly bp = scale_poly_si(w, derivative(w, b), direction);
    const Interval *minus_dx = scale(w, x, -direction);
    Poly secant_f = add_poly(w, scale_poly_si(w, without_constant(b), direction),
                            scale_poly(w, without_constant(a), minus_dx));
    *f = scale_poly_si(w, add_poly(w, secant_f, scale_poly_si(w, mul_poly(w, slope, a), -1)), 2);
    Poly xp = polynomial(w, slope.count + 1);
    if (xp.count) {
        xp.values[0] = x;
        for (size_t i = 0; i < slope.count; ++i)
            xp.values[i + 1] = scale(w, slope.values[i], direction);
    }
    Poly secant_g = add_poly(w, scale_poly_si(w, without_constant(bp), 2 * direction),
                            scale_poly(w, without_constant(ap), minus_dx));
    Poly g_factor = add_poly(w, secant_g, scale_poly_si(w, mul_poly(w, slope, ap), -1));
    const Interval *g0 = sub(w, scale(w, coefficient(w, bp, 0), 2),
                             mul(w, x, coefficient(w, ap, 0)));
    *g = add_poly(w, mul_poly(w, xp, g_factor), scale_poly(w, slope, g0));
}

static Poly launch_residual(Workspace *w, Poly f, Poly g, Poly slope, const Interval *mu) {
    Poly v = polynomial(w, slope.count);
    for (size_t i = 0; i < v.count; ++i)
        v.values[i] = scale(w, slope.values[i], (long)(i + 1));
    return add_poly(w, scale_poly(w, f, mu), scale_poly_si(w, mul_poly(w, v, g), -1));
}

static void include_bounds(Bounds *bounds, const Interval *state, const Interval *forcing) {
    if (!bounds)
        return;
    mpz_set(bounds->state, zmax(bounds->state, state->hi));
    mpz_set(bounds->forcing, zmax(bounds->forcing, forcing->hi));
}

static const Interval *refuse(Workspace *w, const char *reason) {
    if (!w->error)
        w->error = reason;
    return &w->zero;
}

static const Interval *launch(Workspace *w, Poly A, Poly B, Poly Ap, Poly Bp,
                              const Interval *b, const Interval *x, int direction,
                              const Interval *mu, const Interval *reach,
                              unsigned int order, const Interval *tolerance, Bounds *bounds) {
    Poly a = shift(w, A, b), c = shift(w, B, b), f, g;
    const Interval *fb = scale(w, sub(w, coefficient(w, c, 1), mul(w, x, coefficient(w, a, 1))), 2);
    const Interval *fx = scale(w, coefficient(w, a, 0), -2);
    /* Equality of the mixed partials gives G_x = F_b. */
    const Interval *gx = fb;
    const Interval *gb = mul(w, x, sub(w, scale(w, coefficient(w, c, 2), 4),
                                       mul(w, scale(w, x, 2), coefficient(w, a, 2))));
    const Interval *linear = sub(w, gb, mul(w, mu, fx));
    if (mpz_sgn(scale(w, gx, direction)->lo) <= 0)
        return refuse(w, "saddle eigenslope signs did not check");
    const Interval *disc = add(w, mul(w, linear, linear),
                               mul(w, mul(w, scale(w, mu, 4), fb), gx));
    const Interval *k = divide(w, add(w, scale(w, linear, -1), scale(w, square_root(w, disc), direction)),
                               scale(w, gx, 2));
    const Interval *series[ENDPOINT_LAUNCH_ORDER + 1] = {k};
    const Interval *centre[ENDPOINT_LAUNCH_ORDER + 1], *wall[ENDPOINT_LAUNCH_ORDER + 1];
    local_field(w, a, c, x, direction, (Poly){1, series}, &f, &g);
    if (mpz_sgn(k->lo) <= 0 || mpz_sgn(scale(w, coefficient(w, g, 0), direction)->lo) <= 0 ||
        mpz_sgn(scale(w, coefficient(w, f, 0), direction)->lo) <= 0)
        return refuse(w, "positive saddle eigenslope did not check");
    for (size_t n = 1; n <= order; ++n) {
        Poly slope = {n, series};
        local_field(w, a, c, x, direction, slope, &f, &g);
        const Interval *den = sub(w, sub(w, mul(w, mu, fx),
                                          scale(w, coefficient(w, g, 0), (long)(n + 1))),
                                   mul(w, k, gx));
        series[n] = divide(w, scale(w, coefficient(w, launch_residual(w, f, g, slope, mu), n), -1), den);
    }
    for (size_t i = 0; i <= order; ++i)
        wall[i] = centre[i] = midpoint(w, series[i]);
    const Interval *domain = raw(w, w->zero.lo, reach->hi);
    if (mpz_cmp(sub(w, centre[0], tolerance)->hi, k->lo) >= 0 ||
        mpz_cmp(k->hi, add(w, centre[0], tolerance)->lo) >= 0)
        return refuse(w, "the eigenslope is outside its launch walls");
    for (int sign = -1; sign <= 1; sign += 2) {
        wall[0] = add(w, centre[0], scale(w, tolerance, sign));
        Poly p = {order + 1, wall};
        local_field(w, a, c, x, direction, p, &f, &g);
        const Interval *residual = scale(w, evaluate(w, launch_residual(w, f, g, p, mu), domain),
                                          direction * sign);
        if (mpz_sgn(residual->hi) >= 0)
            return refuse(w, "strict inward launch fence failed");
    }
    Poly p = {order + 1, centre};
    const Interval *slope = widen(w, evaluate(w, p, domain), tolerance);
    local_field(w, a, c, x, direction, (Poly){1, &slope}, &f, &g);
    const Interval *fr = scale(w, evaluate(w, f, domain), direction);
    const Interval *gr = scale(w, evaluate(w, g, domain), direction);
    if (mpz_sgn(fr->lo) <= 0 || mpz_sgn(gr->lo) <= 0)
        return refuse(w, "monotonicity on the launch segment failed");
    if (bounds) {
        const Interval *bb = add(w, b, scale(w, domain, direction));
        const Interval *xx = add(w, x, scale(w, mul(w, domain, slope), direction));
        const Interval *Fx = scale(w, evaluate(w, A, bb), -2);
        const Interval *Gx = scale(w, sub(w, evaluate(w, Bp, bb), mul(w, xx, evaluate(w, Ap, bb))), 2);
        /* The common distance cancels in the numerator of the state derivative. */
        const Interval *num = scale(w, sub(w, mul(w, Fx, gr), mul(w, fr, Gx)), direction);
        if (mpz_sgn(num->hi) > 0)
            return refuse(w, "nonpositive launch state derivative did not check");
        include_bounds(bounds, &w->zero, divide(w, fr, gr));
    }
    return add(w, x, mul(w, scale(w, reach, direction), widen(w, evaluate(w, p, reach), tolerance)));
}

static Poly at_step(Workspace *w, Poly p, const Interval *b, const Interval *h) {
    Poly shifted = shift(w, p, b);
    const Interval *power = integer(w, 1);
    for (size_t i = 0; i < shifted.count; ++i) {
        shifted.values[i] = mul(w, shifted.values[i], power);
        power = mul(w, power, h);
    }
    return shifted;
}

/* Coefficients of x(b+h*t), with the field already expressed in t. */
static void taylor_coefficients(Workspace *w, Poly a, Poly c, Poly ap, Poly bp,
                                const Interval *x, const Interval *h,
                                const Interval *mu, size_t order, const Interval **solution) {
    const Interval *g[TAYLOR_ORDER + 1], *factor[TAYLOR_ORDER + 1];
    solution[0] = x;
    for (size_t n = 0; n < order; ++n) {
        const Interval *ax = &w->zero, *xs = &w->zero, *known = &w->zero;
        for (size_t i = 0; i <= n; ++i) {
            ax = add(w, ax, mul(w, solution[i], coefficient(w, ap, n - i)));
            xs = add(w, xs, mul(w, solution[i], coefficient(w, a, n - i)));
        }
        factor[n] = sub(w, scale(w, coefficient(w, bp, n), 2), ax);
        g[n] = &w->zero;
        for (size_t i = 0; i <= n; ++i)
            g[n] = add(w, g[n], mul(w, solution[i], factor[n - i]));
        const Interval *f = scale(w, sub(w, coefficient(w, c, n), xs), 2);
        for (size_t i = 1; i <= n; ++i) {
            const Interval *v = scale(w, solution[n - i + 1], (long)(n - i + 1));
            known = add(w, known, mul(w, v, g[i]));
        }
        solution[n + 1] = divide(w, sub(w, mul(w, mul(w, h, mu), f), known),
                                 scale(w, g[0], (long)(n + 1)));
    }
}

static void taylor(Workspace *w, Poly A, Poly B, Poly Ap, Poly Bp,
                   const Interval *b, const Interval *x, const Interval *h,
                   const Interval *mu, size_t order, const Interval **solution) {
    Poly a = at_step(w, A, b, h), c = at_step(w, B, b, h);
    Poly ap = at_step(w, Ap, b, h), bp = at_step(w, Bp, b, h);
    taylor_coefficients(w, a, c, ap, bp, x, h, mu, order, solution);
}

static const Interval *transport(Workspace *w, Poly A, Poly B, Poly Ap, Poly Bp,
                                 const Interval *entry, const Interval *launch_b,
                                 const Interval *stop, const Interval *mu,
                                 int direction, const Interval *reach, Bounds *bounds) {
    Interval *y = take(w), *b = take(w), *trial = take(w), *travel = take(w);
    interval_set(y, entry);
    interval_set(b, launch_b);
    interval_set(trial, midpoint(w, divide_ui(w, reach, 128)));
    interval_set(travel, reach);
    const Interval *one = integer(w, 1);
    const Interval *half = dyadic(w, 1, 1), *minimum_step = dyadic(w, 1, 30);
    const Interval *mu_mid = midpoint(w, mu);
    const Interval *mu_radius = abs_upper(w, sub(w, mu, mu_mid));
    const Interval *oriented_mu = scale(w, mu, direction);
    Mark step = mark(w);
    for (size_t attempt = 0; attempt < 12000 && !w->error; ++attempt) {
        rewind_workspace(w, step);
        const Interval *distance = scale(w, sub(w, stop, b), direction);
        if (mpz_sgn(distance->lo) <= 0)
            return refuse(w, "invalid section or final step");
        int last = mpz_cmp(distance->hi, trial->lo) <= 0;
        const Interval *h = last ? distance : trial;
        const Interval *length = scale(w, h, direction);
        const Interval *end_b = add(w, b, length);
        const Interval *b_box = hull(w, b, end_b);
        const Interval *ar = evaluate(w, A, b_box), *br = evaluate(w, B, b_box);
        const Interval *apr = evaluate(w, Ap, b_box), *bpr2 = scale(w, evaluate(w, Bp, b_box), 2);
        const Interval *tube = widen(w, y, scale(w, h, 2));
        const Interval *f = NULL, *g = NULL;
        int enclosed = 0;
        /* The Picard inclusion uses the field on the entire travel box. */
        for (size_t i = 0; i < 6; ++i) {
            f = scale(w, sub(w, br, mul(w, tube, ar)), 2);
            g = mul(w, tube, sub(w, bpr2, mul(w, tube, apr)));
            if (mpz_sgn(f->lo) <= 0 || mpz_sgn(g->lo) <= 0)
                break;
            const Interval *velocity = divide(w, mul(w, oriented_mu, f), g);
            const Interval *image = add(w, y, mul(w, raw(w, w->zero.lo, h->hi), velocity));
            if (interior(image, tube)) {
                enclosed = 1;
                break;
            }
            tube = widen(w, hull(w, tube, image), divide_ui(w, h, 4));
        }
        if (!enclosed) {
            interval_set(trial, midpoint(w, divide_ui(w, trial, 2)));
            if (mpz_cmp(trial->lo, minimum_step->lo) < 0)
                return refuse(w, "Picard box or positive velocity failed");
            continue;
        }
        /* One-sided Gronwall, with exp(s) bounded by 1/(1-s). */
        const Interval *gx = sub(w, bpr2, mul(w, scale(w, tube, 2), apr));
        const Interval *num = sub(w, mul(w, scale(w, ar, -2), g), mul(w, f, gx));
        const Interval *jac = divide(w, mul(w, oriented_mu, num), mul(w, g, g));
        mpz_srcptr upper = zmax(w->zero.lo, mul(w, jac, h)->hi);
        if (mpz_cmp(upper, half->lo) > 0) {
            interval_set(trial, midpoint(w, divide_ui(w, trial, 2)));
            continue;
        }
        const Interval *s = raw(w, upper, upper);
        const Interval *ratio = abs_upper(w, divide(w, f, g));
        include_bounds(bounds, jac, ratio);
        const Interval *forcing = mul(w, mul(w, h, mu_radius), ratio);
        const Interval *error = divide(w, add(w, radius(w, y), forcing), sub(w, one, s));
        /* Taylor at the centre and a remainder over the whole Picard box. */
        const Interval *series[TAYLOR_ORDER + 2];
        taylor(w, A, B, Ap, Bp, b, midpoint(w, y), length, mu_mid, TAYLOR_ORDER, series);
        const Interval *centre = &w->zero;
        for (size_t i = 0; i <= TAYLOR_ORDER; ++i)
            centre = add(w, centre, series[i]);
        taylor(w, A, B, Ap, Bp, b_box, tube, length, mu_mid, TAYLOR_ORDER + 1, series);
        interval_set(y, widen(w, add(w, centre, series[TAYLOR_ORDER + 1]), error));
        if (last) {
            rewind_workspace(w, step);
            return y;
        }
        interval_set(b, end_b);
        interval_set(travel, add(w, travel, h));
        const Interval *grow = divide_ui(w, scale(w, trial, 5), 4);
        const Interval *cap = divide_ui(w, travel, 64);
        mpz_srcptr next = zmin(reach->lo, zmin(grow->lo, cap->lo));
        interval_set(trial, raw(w, next, next));
    }
    return refuse(w, "transport step budget exceeded");
}

static const Interval *loss(Workspace *w, Poly A, Poly B, const Interval *C,
                            const Interval *x, const Interval *b) {
    const Interval *factor = sub(w, mul(w, x, evaluate(w, A, b)), scale(w, evaluate(w, B, b), 2));
    return add(w, C, mul(w, x, factor));
}

static long ceiling(Workspace *w, mpz_srcptr upper) {
    mpz_cdiv_q_2exp(w->tmp[0], upper, BITS);
    if (!mpz_fits_slong_p(w->tmp[0])) {
        refuse(w, "wall derivative bound is too large");
        return 0;
    }
    return mpz_get_si(w->tmp[0]);
}

static void uniform_shot(Workspace *w, Poly A, Poly B, Poly Ap, Poly Bp, const Interval *C,
                         const Interval *x, const Interval *b, const Interval *mu,
                         const Interval *reach, const Interval *level, int direction,
                         long *state, long *forcing) {
    Bounds bounds;
    mpz_inits(bounds.state, bounds.forcing, NULL);
    const Interval *far = dyadic(w, 5, 5), *zero = &w->zero;
    const Interval *tol = divide_ui(w, integer(w, 1), 1000);
    const Interval *y = launch(w, A, B, Ap, Bp, b, x, direction, mu, reach,
                               UNIFORM_LAUNCH_ORDER, tol, &bounds);
    const Interval *section_b = add(w, b, scale(w, reach, direction));
    const Interval *sections[] = {direction > 0 ? zero : far, direction > 0 ? far : zero};
    Bounds *active_bounds = &bounds;
    for (size_t i = 0; i < 2 && !w->error; ++i) {
        const Interval *section = sections[i];
        y = transport(w, A, B, Ap, Bp, y, section_b, section, mu, direction, reach, active_bounds);
        section_b = section;
        const Interval *value = loss(w, A, B, C, y, section);
        if ((section == zero && mpz_cmp(value->lo, level->hi) <= 0) ||
            (section != zero && mpz_cmp(level->lo, value->hi) <= 0)) {
            refuse(w, "the common midpoint loss is outside the checked overlap");
            break;
        }
        if (section == zero) {
            *state = ceiling(w, bounds.state);
            *forcing = ceiling(w, bounds.forcing);
            active_bounds = NULL;
        }
    }
    mpz_clears(bounds.state, bounds.forcing, NULL);
}

static void from_dyadic(mpq_t q, mpz_srcptr value) {
    mpz_set(mpq_numref(q), value);
    mpz_set_ui(mpq_denref(q), 1);
    mpz_mul_2exp(mpq_denref(q), mpq_denref(q), BITS);
    mpq_canonicalize(q);
}

static char *rational_text(const mpq_t q) {
    size_t size = mpz_sizeinbase(mpq_numref(q), 10) + mpz_sizeinbase(mpq_denref(q), 10) + 4;
    char *text = malloc(size);
    if (text)
        mpq_get_str(text, 10, q);
    return text;
}

static char *rational_string(mpz_srcptr value) {
    mpq_t q;
    mpq_init(q);
    from_dyadic(q, value);
    char *text = rational_text(q);
    mpq_clear(q);
    return text;
}

static void pack_interval(Workspace *w, char *out[2], const Interval *x) {
    out[0] = rational_string(x->lo);
    out[1] = rational_string(x->hi);
    if (!out[0] || !out[1])
        refuse(w, "could not allocate wall certificate");
}

void spong_wall_bracket_clear(spong_wall_bracket_result *out) {
    if (!out)
        return;
    for (size_t i = 0; i < 2; ++i) {
        for (size_t j = 0; j < 2; ++j) {
            free(out->gaps[i][j]);
            for (size_t k = 0; k < 2; ++k)
                free(out->crossings[i][j][k]);
        }
    }
    memset(out, 0, sizeof(*out));
}

static int wall_parameters(Workspace *w, const spong_wall_bracket_input *in, mpq_t lambda[4]) {
    for (size_t i = 0; i < 2; ++i) {
        if (!parse_rational(lambda[3 * i], &in->original[i]) ||
            !parse_rational(lambda[1 + i], &in->refined[i])) {
            refuse(w, "invalid wall parameter");
            return 0;
        }
    }
    if (mpq_sgn(lambda[0]) <= 0 || mpq_cmp(lambda[0], lambda[1]) >= 0 ||
        mpq_cmp(lambda[1], lambda[2]) >= 0 || mpq_cmp(lambda[2], lambda[3]) >= 0) {
        refuse(w, "the refined bracket must be inside the original positive bracket");
        return 0;
    }
    return 1;
}

int spong_wall_bracket_check(const spong_wall_bracket_input *in, spong_wall_bracket_result *out) {
    if (!out)
        return -1;
    memset(out, 0, sizeof(*out));
    if (!in || !in->alpha || !in->beta || in->alpha_count < 2 || in->beta_count < 2) {
        out->reason = "wall field needs nonconstant alpha and beta";
        return -1;
    }

    Workspace w;
    workspace_init(&w);
    mpq_t lambda[4], tol;
    for (size_t i = 0; i < 4; ++i)
        mpq_init(lambda[i]);
    mpq_init(tol);
    if (!wall_parameters(&w, in, lambda))
        goto done;
    /* Exact Lambda squared before projection onto the dyadic grid. */
    for (size_t i = 0; i < 4; ++i)
        mpq_mul(lambda[i], lambda[i], lambda[i]);
    mpq_set_str(tol, "1/1000000000000000000000", 10);
    const Interval *endpoint_tolerance = rational_bounds(&w, tol, tol);
    const Interval *mu = rational_bounds(&w, lambda[0], lambda[3]);
    const Interval *reach = dyadic(&w, 1, 10);
    Poly A = input_poly(&w, in->alpha, in->alpha_count);
    Poly B = input_poly(&w, in->beta, in->beta_count);
    Poly Ap = derivative(&w, A), Bp = derivative(&w, B);
    const Interval *C = input_interval(&w, &in->loss_constant, &in->loss_constant);
    const Interval *b[] = {input_interval(&w, &in->saddle_b[0][0], &in->saddle_b[0][1]),
                           input_interval(&w, &in->saddle_b[1][0], &in->saddle_b[1][1])};
    const Interval *x[] = {&w.zero, divide(&w, evaluate(&w, B, b[1]), evaluate(&w, A, b[1]))};
    const Interval *level = divide_ui(&w, add(&w, loss(&w, A, B, C, x[0], b[0]),
                                               loss(&w, A, B, C, x[1], b[1])), 2);
    Mark shot = mark(&w);
    for (size_t i = 0; i < 2 && !w.error; ++i) {
        uniform_shot(&w, A, B, Ap, Bp, C, x[i], b[i], mu, reach, level, i ? -1 : 1,
                     &out->state_derivative_upper[i], &out->parameter_forcing_upper[i]);
        rewind_workspace(&w, shot);
    }
    for (size_t i = 0; i < 2 && !w.error; ++i) {
        const Interval *crossings[2];
        mu = rational_bounds(&w, lambda[1+i], lambda[1+i]);
        for (size_t j = 0; j < 2 && !w.error; ++j) {
            int direction = j ? -1 : 1;
            const Interval *entry = launch(&w, A, B, Ap, Bp, b[j], x[j], direction,
                                           mu, reach, ENDPOINT_LAUNCH_ORDER, endpoint_tolerance, NULL);
            const Interval *start = add(&w, b[j], scale(&w, reach, direction));
            crossings[j] = transport(&w, A, B, Ap, Bp, entry, start, &w.zero, mu, direction, reach, NULL);
            if (!w.error)
                pack_interval(&w, out->crossings[i][j], crossings[j]);
        }
        if (!w.error) {
            const Interval *gap = sub(&w, crossings[0], crossings[1]);
            if ((!i && mpz_sgn(gap->hi) >= 0) || (i && mpz_sgn(gap->lo) <= 0))
                refuse(&w, "the refined gap signs did not separate");
            else
                pack_interval(&w, out->gaps[i], gap);
        }
        rewind_workspace(&w, shot);
    }

done:
    out->reason = w.error;
    workspace_clear(&w);
    for (size_t i = 0; i < 4; ++i)
        mpq_clear(lambda[i]);
    mpq_clear(tol);
    return out->reason ? -1 : 0;
}

/* The proof packets use a straight, much thinner launch and polynomial
 * fences. The bracket checker above uses a separate interval Taylor bound. */
typedef struct {
    const Interval *x, *slopes, *b, *entry;
} ShotLaunch;
typedef struct { size_t used, capacity; } ShotCellBuffer;

static ShotLaunch shot_launch(Workspace *w, Poly A, Poly B,
                              const Interval *b, const Interval *x, const Interval *mu,
                              int direction, const Interval *reach, const Interval *margin) {
    Poly a = shift(w, A, b), c = shift(w, B, b);
    const Interval *ap = coefficient(w, a, 1), *bp = coefficient(w, c, 1);
    const Interval *x2 = scale(w, x, 2);
    const Interval *fb = scale(w, sub(w, bp, mul(w, x, ap)), 2);
    const Interval *fx = scale(w, coefficient(w, a, 0), -2);
    const Interval *gx = sub(w, scale(w, bp, 2), mul(w, x2, ap));
    const Interval *gb = mul(w, x, sub(w, scale(w, coefficient(w, c, 2), 4),
                                       mul(w, x2, coefficient(w, a, 2))));
    const Interval *linear = sub(w, gb, mul(w, mu, fx));
    const Interval *disc = add(w, mul(w, linear, linear),
                               mul(w, mul(w, scale(w, mu, 4), fb), gx));
    const Interval *slope = midpoint(w, divide(w, add(w, scale(w, linear, -1),
                                                       scale(w, square_root(w, disc), direction)),
                                              scale(w, gx, 2)));
    const Interval *slopes = widen(w, slope, margin);
    const Interval *rung = midpoint(w, add(w, b, scale(w, reach, direction)));
    /* Allow dependency in the individual root-amplitude check in Isabelle. */
    const Interval *x_box = direction > 0 ? x : widen(w, x, dyadic(w, 1, 160));
    const Interval *entry = add(w, x_box, mul(w, sub(w, rung, b), slopes));
    return (ShotLaunch){x_box, slopes, rung, entry};
}

static Poly shot_defect(Workspace *w, Poly a, Poly b, Poly ap, Poly bp,
                        Poly centre, const Interval *factor) {
    Poly f = scale_poly_si(w, add_poly(w, b, scale_poly_si(w, mul_poly(w, a, centre), -1)), 2);
    Poly g = mul_poly(w, centre, add_poly(w, scale_poly_si(w, bp, 2),
                                          scale_poly_si(w, mul_poly(w, ap, centre), -1)));
    Poly weighted_f = scale_poly(w, f, factor);
    return add_poly(w, weighted_f, scale_poly_si(w, mul_poly(w, derivative(w, centre), g), -1));
}

static int append_shot_cell(Workspace *w, spong_wall_shot_packet *out, ShotCellBuffer *buffer,
                            const Interval *b, int direction, const Interval *h,
                            const Interval *r, const Interval *extra, const Interval *tube,
                            const Interval *const *p) {
    mpz_srcptr columns[SPONG_WALL_CELL_WIDTH] = {
        scale(w, b, direction)->lo, h->lo, r->lo, extra->lo, tube->lo, tube->hi
    };
    for (size_t i = 0; i <= TAYLOR_ORDER; ++i)
        columns[i + 6] = p[i]->lo;

    size_t needed = buffer->used;
    for (size_t i = 0; i < SPONG_WALL_CELL_WIDTH; ++i) {
        size_t len = mpz_sizeinbase(columns[i], 10);
        if (needed > SIZE_MAX - 2 || len > SIZE_MAX - needed - 2) {
            refuse(w, "wall packet cell data is too large");
            return 0;
        }
        needed += len + 2;
    }
    if (needed > buffer->capacity) {
        size_t capacity = buffer->capacity && buffer->capacity <= SIZE_MAX / 2
            ? 2 * buffer->capacity : 4096;
        if (capacity < needed)
            capacity = needed;
        char *cells = realloc(out->cells, capacity);
        if (!cells) {
            refuse(w, "could not allocate wall packet cells");
            return 0;
        }
        out->cells = cells;
        buffer->capacity = capacity;
    }
    for (size_t i = 0; i < SPONG_WALL_CELL_WIDTH; ++i) {
        char *start = out->cells + buffer->used;
        mpz_get_str(start, 10, columns[i]);
        buffer->used += strlen(start) + 1;
    }
    ++out->cell_count;
    return 1;
}

static const Interval *shot_transport(Workspace *w, Poly A, Poly B, Poly Ap, Poly Bp,
                                      const ShotLaunch *launch, const Interval *mu,
                                      const Interval *reach, int direction,
                                      spong_wall_shot_packet *out) {
    Interval *b = take(w), *centre = take(w), *r = take(w);
    Interval *trial = take(w), *travel = take(w);
    const Interval *one = integer(w, 1), *half = dyadic(w, 1, 1);
    const Interval *domain = raw(w, w->zero.lo, one->hi);
    const Interval *rung_padding = dyadic(w, 8, BITS), *tube_padding = dyadic(w, 4, BITS);
    const Interval *forcing_padding = dyadic(w, 5, BITS);
    const Interval *min_step = dyadic(w, 1, 85), *max_step = dyadic(w, 1, 8);
    interval_set(b, launch->b);
    interval_set(centre, midpoint(w, launch->entry));
    interval_set(r, add(w, radius(w, launch->entry), rung_padding));
    interval_set(trial, divide_ui(w, reach, 128));
    interval_set(travel, reach);
    ShotCellBuffer buffer = {0};
    Mark step = mark(w);
    for (size_t attempt = 0; attempt < 12000 && !w->error; ++attempt) {
        rewind_workspace(w, step);
        const Interval *remaining = scale(w, b, -direction);
        if (mpz_sgn(remaining->lo) <= 0)
            return refuse(w, "invalid wall section");
        int last = mpz_cmp(remaining->lo, trial->lo) <= 0;
        const Interval *h = last ? remaining : trial;
        const Interval *length = scale(w, h, direction);
        Poly a = at_step(w, A, b, length), c = at_step(w, B, b, length);
        Poly ap = at_step(w, Ap, b, length), bp = at_step(w, Bp, b, length);
        const Interval *factor = mul(w, length, mu);
        const Interval *p[TAYLOR_ORDER + 1];
        taylor_coefficients(w, a, c, ap, bp, centre, length, mu, TAYLOR_ORDER, p);
        for (size_t i = 0; i <= TAYLOR_ORDER; ++i)
            p[i] = midpoint(w, p[i]);
        Poly poly = {TAYLOR_ORDER + 1, p};
        const Interval *ar = evaluate(w, a, domain), *br = evaluate(w, c, domain);
        const Interval *apr = evaluate(w, ap, domain), *bpr2 = scale(w, evaluate(w, bp, domain), 2);
        const Interval *error = abs_upper(w, evaluate(w, shot_defect(w, a, c, ap, bp, poly, factor), domain));
        const Interval *tube = widen(w, evaluate(w, poly, domain), add(w, scale(w, r, 4), tube_padding));
        const Interval *f = scale(w, sub(w, br, mul(w, tube, ar)), 2);
        const Interval *g = mul(w, tube, sub(w, bpr2, mul(w, tube, apr)));

        const Interval *extra = NULL;
        if (mpz_sgn(f->lo) > 0 && mpz_sgn(g->lo) > 0) {
            const Interval *gx = sub(w, bpr2, mul(w, scale(w, tube, 2), apr));
            const Interval *num = sub(w, mul(w, scale(w, ar, -2), g), mul(w, f, gx));
            const Interval *d = divide(w, mul(w, factor, num), mul(w, g, g));
            mpz_srcptr upper = zmax(w->zero.lo, d->hi);
            if (mpz_cmp(upper, half->lo) < 0) {
                const Interval *growth = raw(w, upper, upper);
                const Interval *forcing = divide(w, error, raw(w, g->lo, g->lo));
                const Interval *total = add(w, add(w, mul(w, growth, r), forcing), forcing_padding);
                const Interval *extra_bound = divide(w, total, sub(w, one, growth));
                if (mpz_cmp(extra_bound->hi, scale(w, r, 3)->lo) < 0)
                    extra = raw(w, extra_bound->hi, extra_bound->hi);
            }
        }

        if (extra) {
            const Interval *lower[TAYLOR_ORDER + 1], *upper[TAYLOR_ORDER + 1];
            memcpy(lower, p, sizeof(lower));
            memcpy(upper, p, sizeof(upper));
            lower[0] = sub(w, p[0], r);
            lower[1] = sub(w, p[1], extra);
            upper[0] = add(w, p[0], r);
            upper[1] = add(w, p[1], extra);
            Poly lo = shot_defect(w, a, c, ap, bp, (Poly){poly.count, lower}, factor);
            if (mpz_sgn(evaluate(w, lo, domain)->lo) > 0) {
                Poly hi = shot_defect(w, a, c, ap, bp, (Poly){poly.count, upper}, factor);
                if (mpz_sgn(evaluate(w, hi, domain)->hi) < 0 && !w->error) {
                    if (!append_shot_cell(w, out, &buffer, b, direction, h, r, extra, tube, p))
                        return &w->zero;
                    interval_set(centre, evaluate(w, poly, one));
                    interval_set(r, add(w, r, extra));
                    if (last)
                        return widen(w, centre, r);
                    interval_set(b, add(w, b, length));
                    interval_set(travel, add(w, travel, h));
                    const Interval *grow = divide_ui(w, scale(w, trial, 5), 4);
                    const Interval *cap = divide_ui(w, travel, 8);
                    mpz_srcptr next = zmin(max_step->lo, zmin(grow->lo, cap->lo));
                    interval_set(trial, raw(w, next, next));
                    continue;
                }
            }
        }
        const Interval *smaller = divide_ui(w, trial, 2);
        interval_set(trial, raw(w, smaller->lo, smaller->lo));
        if (mpz_cmp(trial->lo, min_step->lo) < 0)
            return refuse(w, "could not propose an exact Taylor fence");
    }
    return refuse(w, "wall transport step budget exceeded");
}

/* Exact Horner evaluation and derivative for the B or BN root orientation. */
static int exact_polynomial(const spong_rational_input *coeff, size_t n, const mpq_t point,
                            mpq_t value, mpq_t derivative_value) {
    mpq_t c;
    mpq_init(c);
    mpq_set_ui(value, 0, 1);
    mpq_set_ui(derivative_value, 0, 1);
    int ok = 1;
    while (n-- > 0) {
        if (!parse_rational(c, &coeff[n])) {
            ok = 0;
            break;
        }
        mpq_mul(derivative_value, derivative_value, point);
        mpq_add(derivative_value, derivative_value, value);
        mpq_mul(value, value, point);
        mpq_add(value, value, c);
    }
    mpq_clear(c);
    return ok;
}

static int shot_root_up(Workspace *w, const spong_wall_bracket_input *in,
                        const Interval *b, int direction) {
    mpq_t point, a, ap, c, cp;
    mpq_inits(point, a, ap, c, cp, NULL);
    /* Upper edge in the reflected chart, converted back to the base b. */
    from_dyadic(point, direction > 0 ? b->hi : b->lo);
    int ok = exact_polynomial(in->beta, in->beta_count, point, c, cp);
    if (ok && direction < 0) {
        ok = exact_polynomial(in->alpha, in->alpha_count, point, a, ap);
        mpq_mul(ap, ap, c);
        mpq_mul(cp, cp, a);
        mpq_mul_2exp(cp, cp, 1);
        mpq_sub(ap, ap, cp);
        mpq_mul(c, c, ap);
    }
    if (!ok)
        refuse(w, "invalid polynomial in wall root orientation");
    int up = ok && mpq_sgn(c) > 0;
    mpq_clears(point, a, ap, c, cp, NULL);
    return up;
}

static void pack_physical(Workspace *w, char *out[2], const Interval *x, const mpq_t lambda) {
    mpq_t q;
    mpq_init(q);
    from_dyadic(q, x->lo);
    mpq_div(q, q, lambda);
    out[0] = rational_text(q);
    from_dyadic(q, x->hi);
    mpq_div(q, q, lambda);
    out[1] = rational_text(q);
    mpq_clear(q);
    if (!out[0] || !out[1])
        refuse(w, "could not allocate wall packet enclosure");
}

void spong_wall_shot_clear(spong_wall_shot_result *out) {
    if (!out)
        return;
    for (size_t i = 0; i < SPONG_WALL_SHOT_COUNT; ++i) {
        spong_wall_shot_packet *shot = &out->shots[i];
        for (size_t j = 0; j < 2; ++j) {
            free(shot->saddle_a[j]);
            free(shot->saddle_b[j]);
            free(shot->slopes[j]);
            free(shot->launch_box[j]);
            free(shot->section_box[j]);
        }
        free(shot->reach);
        free(shot->launch_b);
        free(shot->cells);
    }
    memset(out, 0, sizeof(*out));
}

static int wall_shots_propose(const spong_wall_bracket_input *in, spong_wall_shot_result *out,
                              int uniform) {
    if (!out)
        return -1;
    memset(out, 0, sizeof(*out));
    if (!in || !in->alpha || !in->beta || in->alpha_count < 2 || in->beta_count < 2) {
        out->reason = "wall field needs nonconstant alpha and beta";
        return -1;
    }
    Workspace w;
    workspace_init(&w);
    mpq_t lambda[4], squared, wide_upper, margin_q, one;
    for (size_t i = 0; i < 4; ++i)
        mpq_init(lambda[i]);
    mpq_inits(squared, wide_upper, margin_q, one, NULL);
    if (uniform) {
        if (!parse_rational(lambda[0], &in->original[0]) ||
            !parse_rational(lambda[3], &in->original[1]) ||
            mpq_sgn(lambda[0]) <= 0 || mpq_cmp(lambda[0], lambda[3]) >= 0) {
            refuse(&w, "the original wall bracket must be positive and ordered");
            goto done;
        }
        mpq_mul(wide_upper, lambda[3], lambda[3]);
    } else if (!wall_parameters(&w, in, lambda)) {
        goto done;
    }
    mpq_set_ui(one, 1, 1);
    mpq_set_str(margin_q, uniform ? "1/400" : "1/10000000000000", 10);
    const Interval *margin = rational_bounds(&w, margin_q, margin_q);
    if (uniform && in->uniform_slope_margin_shift)
        margin = dyadic(&w, 1, in->uniform_slope_margin_shift);

    Poly A = input_poly(&w, in->alpha, in->alpha_count), B = input_poly(&w, in->beta, in->beta_count);
    Poly Ap = derivative(&w, A), Bp = derivative(&w, B);
    const Interval *b[] = {input_interval(&w, &in->saddle_b[0][0], &in->saddle_b[0][1]),
                           input_interval(&w, &in->saddle_b[1][0], &in->saddle_b[1][1])};
    const Interval *x[] = {&w.zero, divide(&w, evaluate(&w, B, b[1]), evaluate(&w, A, b[1]))};
    unsigned int reach_shift = uniform ? 15 : 58;
    if (uniform && in->uniform_reach_shift)
        reach_shift = in->uniform_reach_shift;
    const Interval *reach = dyadic(&w, 1, reach_shift);
    Mark shot_start = mark(&w);
    size_t count = uniform ? 2 : SPONG_WALL_SHOT_COUNT;
    for (size_t i = 0; i < count && !w.error; ++i) {
        spong_wall_shot_packet *packet = &out->shots[i];
        size_t saddle = i % 2;
        size_t parameter = uniform ? 0 : 1 + i / 2;
        int direction = saddle ? -1 : 1;
        mpq_mul(squared, lambda[parameter], lambda[parameter]);
        const Interval *mu = rational_bounds(&w, squared, uniform ? wide_upper : squared);
        ShotLaunch launch = shot_launch(&w, A, B, b[saddle], x[saddle], mu, direction, reach, margin);
        const Interval *section = shot_transport(&w, A, B, Ap, Bp, &launch, mu, reach, direction, packet);
        if (w.error)
            break;
        packet->direction = direction;
        packet->root_up = shot_root_up(&w, in, b[saddle], direction);
        packet->reach = rational_string(scale(&w, reach, 2)->lo);
        packet->launch_b = rational_string(scale(&w, launch.b, direction)->lo);
        if (!packet->reach || !packet->launch_b)
            refuse(&w, "could not allocate wall packet launch data");
        pack_interval(&w, packet->saddle_b, scale(&w, b[saddle], direction));
        mpq_srcptr scale_x = uniform ? one : lambda[parameter];
        pack_physical(&w, packet->saddle_a, launch.x, scale_x);
        pack_physical(&w, packet->slopes, scale(&w, launch.slopes, direction), scale_x);
        pack_physical(&w, packet->launch_box, launch.entry, scale_x);
        pack_physical(&w, packet->section_box, section, scale_x);
        rewind_workspace(&w, shot_start);
    }

done:
    out->reason = w.error;
    workspace_clear(&w);
    for (size_t i = 0; i < 4; ++i)
        mpq_clear(lambda[i]);
    mpq_clears(squared, wide_upper, margin_q, one, NULL);
    return out->reason ? -1 : 0;
}

int spong_wall_shot_propose(const spong_wall_bracket_input *in, spong_wall_shot_result *out) {
    return wall_shots_propose(in, out, 0);
}

int spong_wall_uniform_propose(const spong_wall_bracket_input *in, spong_wall_shot_result *out) {
    if (in && out && (in->uniform_reach_shift > 80 || in->uniform_slope_margin_shift > 100)) {
        memset(out, 0, sizeof(*out));
        out->reason = "uniform launch proposal shifts exceed the dyadic precision budget";
        return -1;
    }
    return wall_shots_propose(in, out, 1);
}
