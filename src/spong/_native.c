#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <float.h>
#include <gmp.h>
#include <limits.h>
#include <math.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#include "spong/spong_arrival.h"
#include "spong/spong_continue.h"
#include "spong/spong_exact.h"
#include "spong/spong_gauss2.h"
#include "spong/spong_geometry.h"
#include "spong/spong_jet.h"
#include "spong/spong_local.h"
#include "spong/spong_potential.h"
#include "spong/spong_resolution.h"
#include "spong/spong_smale.h"
#include "spong/spong_topology.h"
#include "spong/spong_wall_bracket.h"

typedef struct {
    PyObject_HEAD Py_ssize_t na, nap, napp, nb, nbp, nbpp, nn, nnp;
    double *a, *ap, *app, *b, *bp, *bpp, *n, *np;
} Kernel;

/* Adapter over spong_jet (spong/spong_jet.h): owns the coefficient
 * storage; the jet view is what the library computes on. */
typedef struct {
    PyObject_HEAD double **c[2];
    size_t *n[2];
    int rows[2];
    spong_jet jet;
} LocalKernel;

typedef struct {
    PyObject_HEAD spong_sturm_plan *plan;
    spong_sturm_analysis analysis;
} NativeSturmPlan;

typedef struct {
    PyObject_HEAD Py_buffer first;
    Py_buffer second;
    spong_contact_scan *scan;
} NativeContactScan;

static int contact_buffer(PyObject *object, Py_buffer *view);

static const double SQRT3 = 1.73205080756887729352744634150587237;
static const double SQRT15 = 3.87298334620741688517926539978239961;
/* ill-conditioning trip for the closed-form stage solve; see gauss.py */
static const double STAGE_GUARD = 1e-6;
static const double NEWTON_TOL = 1e-13;
static const int NEWTON_MAX = 30;
/* Evaluation-floor convergence: a stage is converged when every residual is
 * within NOISE_C times f's evaluation floor at that stage point.  See
 * gauss._NOISE_C for the measurement that forced this. */
static const double NOISE_C = 4.0;

static double horner(const double *c, Py_ssize_t n, double x) {
    double acc = 0.0;
    for (Py_ssize_t i = n; i-- > 0;) {
        acc = acc * x + c[i];
    }
    return acc;
}

/* Horner on |c_i| at |x|: the running-error bound's building block. */
static double horner_abs(const double *c, Py_ssize_t n, double x) {
    double acc = 0.0, ax = fabs(x);
    for (Py_ssize_t i = n; i-- > 0;) {
        acc = acc * ax + fabs(c[i]);
    }
    return acc;
}

static int copy_seq(PyObject *obj, double **out, Py_ssize_t *n_out) {
    PyObject *seq = PySequence_Fast(obj, "coefficients must be a sequence");
    if (seq == NULL) {
        return -1;
    }
    Py_ssize_t n = PySequence_Fast_GET_SIZE(seq);
    if (n < 1) {
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError, "coefficient sequence is empty");
        return -1;
    }
    double *v = (double *)PyMem_Calloc((size_t)n, sizeof(double));
    if (v == NULL) {
        Py_DECREF(seq);
        PyErr_NoMemory();
        return -1;
    }
    PyObject **items = PySequence_Fast_ITEMS(seq);
    for (Py_ssize_t i = 0; i < n; i++) {
        v[i] = PyFloat_AsDouble(items[i]);
        if (PyErr_Occurred()) {
            PyMem_Free(v);
            Py_DECREF(seq);
            return -1;
        }
    }
    Py_DECREF(seq);
    *out = v;
    *n_out = n;
    return 0;
}

static void Kernel_dealloc(Kernel *self) {
    PyMem_Free(self->a);
    PyMem_Free(self->ap);
    PyMem_Free(self->app);
    PyMem_Free(self->b);
    PyMem_Free(self->bp);
    PyMem_Free(self->bpp);
    PyMem_Free(self->n);
    PyMem_Free(self->np);
    Py_TYPE(self)->tp_free((PyObject *)self);
}

static int Kernel_init(Kernel *self, PyObject *args, PyObject *kwds) {
    PyObject *a, *ap, *app, *b, *bp, *bpp, *n, *np;
    static char *kwlist[] = {"a", "ap", "app", "b", "bp", "bpp", "n", "np", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "OOOOOOOO", kwlist, &a, &ap, &app, &b,
                                     &bp, &bpp, &n, &np)) {
        return -1;
    }
    if (copy_seq(a, &self->a, &self->na) < 0 ||
        copy_seq(ap, &self->ap, &self->nap) < 0 ||
        copy_seq(app, &self->app, &self->napp) < 0 ||
        copy_seq(b, &self->b, &self->nb) < 0 ||
        copy_seq(bp, &self->bp, &self->nbp) < 0 ||
        copy_seq(bpp, &self->bpp, &self->nbpp) < 0 ||
        copy_seq(n, &self->n, &self->nn) < 0 ||
        copy_seq(np, &self->np, &self->nnp) < 0) {
        return -1;
    }
    return 0;
}

static void eval_base(Kernel *k, double x, double *A, double *Ap, double *App,
                      double *B, double *Bp, double *Bpp, double *Nv, double *Np) {
    *A = horner(k->a, k->na, x);
    *Ap = horner(k->ap, k->nap, x);
    *App = horner(k->app, k->napp, x);
    *B = horner(k->b, k->nb, x);
    *Bp = horner(k->bp, k->nbp, x);
    *Bpp = horner(k->bpp, k->nbpp, x);
    *Nv = horner(k->n, k->nn, x);
    *Np = horner(k->np, k->nnp, x);
}

static double slow_fj(void *ctx, double b, double w, double *jac) {
    Kernel *k = (Kernel *)ctx;
    double A, Ap, App, B, Bp, Bpp, Nv, Np;
    eval_base(k, b, &A, &Ap, &App, &B, &Bp, &Bpp, &Nv, &Np);
    double A2 = A * A;
    double asp = Bp / A - B * Ap / A2;
    double Pv = B * Nv / A2 + Ap * w * w - 2.0 * A * w * asp;
    if (jac != NULL) {
        double P_w = 2.0 * Ap * w - 2.0 * A * asp;
        *jac = 2.0 * A / Pv - 2.0 * A * w * P_w / (Pv * Pv);
    }
    return 2.0 * A * w / Pv - asp;
}

static double fast_fj(void *ctx, double w, double b, double *jac) {
    Kernel *k = (Kernel *)ctx;
    double A, Ap, App, B, Bp, Bpp, Nv, Np;
    eval_base(k, b, &A, &Ap, &App, &B, &Bp, &Bpp, &Nv, &Np);
    double A2 = A * A;
    double A3 = A2 * A;
    double asp = Bp / A - B * Ap / A2;
    double aspp = ((Bpp * A - B * App) / A2 - 2.0 * Ap * (Bp * A - B * Ap) / A3);
    double up = B * Nv / A2;
    double upp = ((Bp * Nv + B * Np) / A2 - 2.0 * B * Nv * Ap / A3);
    double Pv = up + Ap * w * w - 2.0 * A * w * asp;
    double D = 2.0 * A * w - asp * Pv;
    if (jac != NULL) {
        double P_b = upp + App * w * w - 2.0 * w * (Ap * asp + A * aspp);
        double D_b = 2.0 * Ap * w - aspp * Pv - asp * P_b;
        *jac = (P_b * D - Pv * D_b) / (D * D);
    }
    return Pv / D;
}

/* Evaluation floors of the two chart right-hand sides: the FIRST-ORDER
 * running-error bound of the computed expression, propagated operation by
 * operation (E(Horner of degree n) = n*sum|c_i||x|^i; E(xy) = |x|E(y) +
 * |y|E(x) + |xy|; E(x/y) = (E(x) + |x/y|E(y))/|y| + |x/y|; E(x+y) = E(x) +
 * E(y) + |x+y|), times eps.  charts.slow_floor_s / fast_floor_s, term for
 * term. */
typedef double (*FLOOR)(void *, double, double);

static void floor_parts(Kernel *k, double b, double w, double *A_, double *EA_,
                        double *asp_, double *Easp_, double *Pv_, double *EP_) {
    double A = horner(k->a, k->na, b), Ap = horner(k->ap, k->nap, b);
    double B = horner(k->b, k->nb, b), Bp = horner(k->bp, k->nbp, b);
    double Nv = horner(k->n, k->nn, b);
    double EA = (double)k->na * horner_abs(k->a, k->na, b);
    double EAp = (double)k->nap * horner_abs(k->ap, k->nap, b);
    double EB = (double)k->nb * horner_abs(k->b, k->nb, b);
    double EBp = (double)k->nbp * horner_abs(k->bp, k->nbp, b);
    double EN = (double)k->nn * horner_abs(k->n, k->nn, b);
    double aA = fabs(A), A2 = A * A;
    double t1 = Bp / A;
    double Et1 = (EBp + fabs(t1) * EA) / aA + fabs(t1);
    double t2 = B * Ap / A2;
    double Et2 =
        (fabs(Ap) * EB + fabs(B) * EAp) / A2 + fabs(t2) * (2.0 * EA / aA + 1.0);
    double asp = t1 - t2;
    double Easp = Et1 + Et2 + fabs(asp);
    double up = B * Nv / A2;
    double Eup = (fabs(Nv) * EB + fabs(B) * EN) / A2 + fabs(up) * (2.0 * EA / aA + 1.0);
    double Pv = up + Ap * w * w - 2.0 * A * w * asp;
    double EP = Eup + w * w * EAp + fabs(Ap * w * w) +
                2.0 * fabs(w) * (fabs(asp) * EA + aA * Easp) + 2.0 * fabs(A * w * asp) +
                fabs(Pv);
    *A_ = A;
    *EA_ = EA;
    *asp_ = asp;
    *Easp_ = Easp;
    *Pv_ = Pv;
    *EP_ = EP;
}

static double slow_floor(void *ctx, double b, double w) {
    double A, EA, asp, Easp, Pv, EP;
    floor_parts((Kernel *)ctx, b, w, &A, &EA, &asp, &Easp, &Pv, &EP);
    double t = 2.0 * A * w / Pv;
    double Et = (2.0 * fabs(w) * EA + fabs(t) * EP) / fabs(Pv) + fabs(t);
    return DBL_EPSILON * (Et + Easp + fabs(t - asp));
}

static double fast_floor(void *ctx, double w, double b) {
    double A, EA, asp, Easp, Pv, EP;
    floor_parts((Kernel *)ctx, b, w, &A, &EA, &asp, &Easp, &Pv, &EP);
    double D = 2.0 * A * w - asp * Pv;
    double ED = 2.0 * fabs(w) * EA + fabs(asp) * EP + fabs(Pv) * Easp + fabs(asp * Pv) +
                fabs(D);
    double f = Pv / D;
    return DBL_EPSILON * ((EP + fabs(f) * ED) / fabs(D) + fabs(f));
}

typedef double (*FJ)(void *, double, double, double *);

/* fl may be NULL: then only the tol*(1+|K|) test applies. */
static double gl4_step(void *ctx, FJ fj, FLOOR fl, double x, double y, double h) {
    const double c1 = 0.5 - SQRT3 / 6.0;
    const double c2 = 0.5 + SQRT3 / 6.0;
    const double a11 = 0.25;
    const double a12 = 0.25 - SQRT3 / 6.0;
    const double a21 = 0.25 + SQRT3 / 6.0;
    const double a22 = 0.25;
    double x1 = x + c1 * h;
    double x2 = x + c2 * h;
    double K1 = fj(ctx, x, y, NULL);
    double K2 = K1;
    int converged = 0;
    for (int it = 0; it < NEWTON_MAX; it++) {
        double Y1 = y + h * (a11 * K1 + a12 * K2);
        double Y2 = y + h * (a21 * K1 + a22 * K2);
        double f1 = fj(ctx, x1, Y1, NULL);
        double f2 = fj(ctx, x2, Y2, NULL);
        double r1 = K1 - f1;
        double r2 = K2 - f2;
        double m = fabs(K1) > fabs(K2) ? fabs(K1) : fabs(K2);
        double r = fabs(r1) > fabs(r2) ? fabs(r1) : fabs(r2);
        if (r < NEWTON_TOL * (1.0 + m)) {
            converged = 1;
            break;
        }
        if (fl != NULL && it > 0 && fabs(r1) <= NOISE_C * fl(ctx, x1, Y1) &&
            fabs(r2) <= NOISE_C * fl(ctx, x2, Y2)) {
            converged = 1;
            break;
        }
        double J1, J2;
        (void)fj(ctx, x1, Y1, &J1);
        (void)fj(ctx, x2, Y2, &J2);
        double m11 = 1.0 - h * a11 * J1;
        double m12 = -h * a12 * J1;
        double m21 = -h * a21 * J2;
        double m22 = 1.0 - h * a22 * J2;
        double det = m11 * m22 - m12 * m21;
        double d1 = (-m22 * r1 + m12 * r2) / det;
        double d2 = (m21 * r1 - m11 * r2) / det;
        K1 += d1;
        K2 += d2;
        if (fmax(fabs(d1), fabs(d2)) < NEWTON_TOL * (1.0 + m)) {
            converged = 1;
            break;
        }
    }
    if (!converged)
        return NAN;
    return y + h * 0.5 * (K1 + K2);
}

/* 3-stage Gauss (IRK6-GL), closed-form 3x3 stage Newton by adjugate.
 *
 * Safe rather than merely convenient: det(I - zA) is the (3,3) Pade
 * denominator of exp, whose roots all have Re z > 0 (A-stability), so for
 * dissipative h*lambda the stage matrix cannot be singular and |det| GROWS
 * like |z|^3/120.  cond_2 saturates at 10.44 (frozen D) / 24.6 (varying D),
 * flat to |z| = 1e14.  Entries are essentially exact, so small backward error
 * IS small forward error and no refinement is needed; the only guard required
 * is the ill-conditioning trip below.  Must stay bit-comparable with
 * gauss.gl6_scalar -- tests/test_native_parity.py pins that. */
static double gl6_step(void *ctx, FJ fj, FLOOR fl, double x, double y, double h) {
    const double c1 = 0.5 - SQRT15 / 10.0;
    const double c2 = 0.5;
    const double c3 = 0.5 + SQRT15 / 10.0;
    const double a11 = 5.0 / 36.0;
    const double a12 = 2.0 / 9.0 - SQRT15 / 15.0;
    const double a13 = 5.0 / 36.0 - SQRT15 / 30.0;
    const double a21 = 5.0 / 36.0 + SQRT15 / 24.0;
    const double a22 = 2.0 / 9.0;
    const double a23 = 5.0 / 36.0 - SQRT15 / 24.0;
    const double a31 = 5.0 / 36.0 + SQRT15 / 30.0;
    const double a32 = 2.0 / 9.0 + SQRT15 / 15.0;
    const double a33 = 5.0 / 36.0;
    double x1 = x + c1 * h;
    double x2 = x + c2 * h;
    double x3 = x + c3 * h;
    double K1 = fj(ctx, x, y, NULL);
    double K2 = K1;
    double K3 = K1;
    int converged = 0;
    /* Preserve full Newton as the normal fast path.  If it exhausts its
     * iteration budget, restart from the Euler stages and globalize the same
     * Newton direction with Armijo descent of 1/2 ||stage residual||^2.
     * The Python reference solver has long had this restart; keeping it out
     * of the production C path made a finite arrival fail at the spatial
     * step floor even though the stage equations still had a usable basin. */
    for (int pass = 0; pass < 2 && !converged; pass++) {
        K1 = fj(ctx, x, y, NULL);
        K2 = K1;
        K3 = K1;
        for (int it = 0; it < NEWTON_MAX; it++) {
            double Y1 = y + h * (a11 * K1 + a12 * K2 + a13 * K3);
            double Y2 = y + h * (a21 * K1 + a22 * K2 + a23 * K3);
            double Y3 = y + h * (a31 * K1 + a32 * K2 + a33 * K3);
            double r1 = K1 - fj(ctx, x1, Y1, NULL);
            double r2 = K2 - fj(ctx, x2, Y2, NULL);
            double r3 = K3 - fj(ctx, x3, Y3, NULL);
            double m = fabs(K1);
            if (fabs(K2) > m)
                m = fabs(K2);
            if (fabs(K3) > m)
                m = fabs(K3);
            double r = fabs(r1);
            if (fabs(r2) > r)
                r = fabs(r2);
            if (fabs(r3) > r)
                r = fabs(r3);
            if (r < NEWTON_TOL * (1.0 + m)) {
                converged = 1;
                break;
            }
            if (fl != NULL && it > 0 && fabs(r1) <= NOISE_C * fl(ctx, x1, Y1) &&
                fabs(r2) <= NOISE_C * fl(ctx, x2, Y2) &&
                fabs(r3) <= NOISE_C * fl(ctx, x3, Y3)) {
                converged = 1;
                break;
            }
            double J1, J2, J3;
            (void)fj(ctx, x1, Y1, &J1);
            (void)fj(ctx, x2, Y2, &J2);
            (void)fj(ctx, x3, Y3, &J3);
            double m11 = 1.0 - h * a11 * J1;
            double m12 = -h * a12 * J1;
            double m13 = -h * a13 * J1;
            double m21 = -h * a21 * J2;
            double m22 = 1.0 - h * a22 * J2;
            double m23 = -h * a23 * J2;
            double m31 = -h * a31 * J3;
            double m32 = -h * a32 * J3;
            double m33 = 1.0 - h * a33 * J3;
            /* ROW-SCALE first: the adjugate forms TRIPLE products, so unscaled it
             * overflows ~1e150 against the 2x2's ~1e300.  Found out of sample as a
             * NaN step on a random portrait GL4 handled.  Scaling row i and r_i by
             * the row inf-norm leaves dK unchanged and bounds every entry by 1, so
             * the Hadamard ratio is just |det| of the scaled matrix. */
            double n1 = fabs(m11);
            if (fabs(m12) > n1)
                n1 = fabs(m12);
            if (fabs(m13) > n1)
                n1 = fabs(m13);
            double n2 = fabs(m21);
            if (fabs(m22) > n2)
                n2 = fabs(m22);
            if (fabs(m23) > n2)
                n2 = fabs(m23);
            double n3 = fabs(m31);
            if (fabs(m32) > n3)
                n3 = fabs(m32);
            if (fabs(m33) > n3)
                n3 = fabs(m33);
            if (n1 == 0.0 || n2 == 0.0 || n3 == 0.0) {
                return NAN;
            }
            /* Row-equilibrate, then LU with PARTIAL PIVOTING: half the flops of
             * an adjugate, determinant just as free (product of pivots), and every
             * multiplier bounded by 1 -- removing the overflow hazard structurally
             * (the unscaled adjugate died at |h*J| ~ 1e150 on triple products).
             * Must stay bit-comparable with gauss.gl6_scalar. */
            double A_[3][3] = {{m11 / n1, m12 / n1, m13 / n1},
                               {m21 / n2, m22 / n2, m23 / n2},
                               {m31 / n3, m32 / n3, m33 / n3}};
            double v_[3] = {r1 / n1, r2 / n2, r3 / n3};
            double det = 1.0;
            for (int col = 0; col < 3; col++) {
                int p = col;
                double big = fabs(A_[col][col]);
                for (int row = col + 1; row < 3; row++) {
                    if (fabs(A_[row][col]) > big) {
                        big = fabs(A_[row][col]);
                        p = row;
                    }
                }
                if (p != col) {
                    for (int k2 = 0; k2 < 3; k2++) {
                        double t = A_[col][k2];
                        A_[col][k2] = A_[p][k2];
                        A_[p][k2] = t;
                    }
                    double t = v_[col];
                    v_[col] = v_[p];
                    v_[p] = t;
                    det = -det;
                }
                double piv = A_[col][col];
                det *= piv;
                if (piv == 0.0)
                    break;
                for (int row = col + 1; row < 3; row++) {
                    double f2 = A_[row][col] / piv;
                    for (int k2 = col; k2 < 3; k2++) {
                        A_[row][k2] -= f2 * A_[col][k2];
                    }
                    v_[row] -= f2 * v_[col];
                }
            }
            /* |det| of the equilibrated matrix IS the Hadamard ratio */
            if (fabs(det) < STAGE_GUARD) {
                return NAN; /* caller rejects the step; it halves */
            }
            double d3 = v_[2] / A_[2][2];
            double d2 = (v_[1] - A_[1][2] * d3) / A_[1][1];
            double d1 = (v_[0] - A_[0][1] * d2 - A_[0][2] * d3) / A_[0][0];
            double alpha = 1.0;
            if (pass == 1) {
                double phi = 0.5 * (r1 * r1 + r2 * r2 + r3 * r3);
                int accepted = 0;
                for (int ls = 0; ls <= 12; ls++) {
                    double C1 = K1 - alpha * d1;
                    double C2 = K2 - alpha * d2;
                    double C3 = K3 - alpha * d3;
                    double Z1 = y + h * (a11 * C1 + a12 * C2 + a13 * C3);
                    double Z2 = y + h * (a21 * C1 + a22 * C2 + a23 * C3);
                    double Z3 = y + h * (a31 * C1 + a32 * C2 + a33 * C3);
                    double q1 = C1 - fj(ctx, x1, Z1, NULL);
                    double q2 = C2 - fj(ctx, x2, Z2, NULL);
                    double q3 = C3 - fj(ctx, x3, Z3, NULL);
                    double phic = 0.5 * (q1 * q1 + q2 * q2 + q3 * q3);
                    if (isfinite(phic) && phic <= phi * (1.0 - 1e-4 * alpha)) {
                        accepted = 1;
                        break;
                    }
                    alpha *= 0.5;
                }
                if (!accepted)
                    break;
            }
            K1 -= alpha * d1;
            K2 -= alpha * d2;
            K3 -= alpha * d3;
            double d = fmax(fabs(d1), fmax(fabs(d2), fabs(d3)));
            /* A tiny line-search alpha is not convergence: the undamped Newton
             * correction measures the stage-equation error.  Using alpha*d here
             * can accept a stalled Armijo iteration as a solution. */
            (void)d; /* convergence is certified by the residual at loop head */
        }
    }
    if (!converged)
        return NAN;
    return y + h * (5.0 / 18.0 * K1 + 4.0 / 9.0 * K2 + 5.0 / 18.0 * K3);
}

static PyObject *Kernel_slow_step(Kernel *self, PyObject *args) {
    double x, y, h;
    if (!PyArg_ParseTuple(args, "ddd", &x, &y, &h)) {
        return NULL;
    }
    return PyFloat_FromDouble(gl6_step(self, slow_fj, slow_floor, x, y, h));
}

static PyObject *Kernel_fast_step(Kernel *self, PyObject *args) {
    double x, y, h;
    if (!PyArg_ParseTuple(args, "ddd", &x, &y, &h)) {
        return NULL;
    }
    return PyFloat_FromDouble(gl6_step(self, fast_fj, fast_floor, x, y, h));
}

static PyObject *Kernel_slow_step_gl4(Kernel *self, PyObject *args) {
    double x, y, h;
    if (!PyArg_ParseTuple(args, "ddd", &x, &y, &h)) {
        return NULL;
    }
    return PyFloat_FromDouble(gl4_step(self, slow_fj, slow_floor, x, y, h));
}

static PyObject *Kernel_fast_step_gl4(Kernel *self, PyObject *args) {
    double x, y, h;
    if (!PyArg_ParseTuple(args, "ddd", &x, &y, &h)) {
        return NULL;
    }
    return PyFloat_FromDouble(gl4_step(self, fast_fj, fast_floor, x, y, h));
}

static PyObject *Kernel_velocities(Kernel *self, PyObject *args) {
    double b, w;
    if (!PyArg_ParseTuple(args, "dd", &b, &w)) {
        return NULL;
    }
    double A, Ap, App, B, Bp, Bpp, Nv, Np;
    eval_base(self, b, &A, &Ap, &App, &B, &Bp, &Bpp, &Nv, &Np);
    double A2 = A * A;
    double asp = Bp / A - B * Ap / A2;
    double Pv = B * Nv / A2 + Ap * w * w - 2.0 * A * w * asp;
    return Py_BuildValue("dd", -Pv, -2.0 * A * w + asp * Pv);
}

static PyObject *Kernel_slow_fixed_point(Kernel *self, PyObject *args) {
    PyObject *grid_obj;
    double tol = 1e-13;
    int max_iter = 40;
    if (!PyArg_ParseTuple(args, "O|di", &grid_obj, &tol, &max_iter))
        return NULL;
    PyObject *grid = PySequence_Fast(grid_obj, "b_grid must be a sequence");
    if (grid == NULL)
        return NULL;
    Py_ssize_t n = PySequence_Fast_GET_SIZE(grid);
    if (n < 5) {
        Py_DECREF(grid);
        PyErr_SetString(PyExc_ValueError,
                        "native graph transform requires at least 5 grid points");
        return NULL;
    }
    double *b = PyMem_Malloc((size_t)n * sizeof(double));
    double *A = PyMem_Malloc((size_t)n * sizeof(double));
    double *Ap = PyMem_Malloc((size_t)n * sizeof(double));
    double *asp = PyMem_Malloc((size_t)n * sizeof(double));
    double *up = PyMem_Malloc((size_t)n * sizeof(double));
    double *w = PyMem_Malloc((size_t)n * sizeof(double));
    double *wp = PyMem_Malloc((size_t)n * sizeof(double));
    double *wn = PyMem_Malloc((size_t)n * sizeof(double));
    if (!b || !A || !Ap || !asp || !up || !w || !wp || !wn) {
        PyMem_Free(b);
        PyMem_Free(A);
        PyMem_Free(Ap);
        PyMem_Free(asp);
        PyMem_Free(up);
        PyMem_Free(w);
        PyMem_Free(wp);
        PyMem_Free(wn);
        Py_DECREF(grid);
        return PyErr_NoMemory();
    }
    PyObject **items = PySequence_Fast_ITEMS(grid);
    for (Py_ssize_t i = 0; i < n; i++) {
        b[i] = PyFloat_AsDouble(items[i]);
        if (PyErr_Occurred())
            goto fail;
    }
    Py_DECREF(grid);
    grid = NULL;
    double h = b[1] - b[0];
    if (!isfinite(h) || h == 0.0) {
        PyErr_SetString(PyExc_ValueError, "b_grid spacing must be finite and nonzero");
        goto fail;
    }
    for (Py_ssize_t i = 1; i < n - 1; i++) {
        double di = b[i + 1] - b[i];
        if (fabs(di - h) > 1e-12 * fabs(h)) {
            PyErr_SetString(PyExc_ValueError,
                            "native graph transform requires a uniform grid");
            goto fail;
        }
    }
    for (Py_ssize_t i = 0; i < n; i++) {
        double App, B, Bp, Bpp, Nv, Np;
        eval_base(self, b[i], &A[i], &Ap[i], &App, &B, &Bp, &Bpp, &Nv, &Np);
        double A2 = A[i] * A[i];
        asp[i] = Bp / A[i] - B * Ap[i] / A2;
        up[i] = B * Nv / A2;
        w[i] = asp[i] * up[i] / (2.0 * A[i]);
    }
    double rel = INFINITY;
    int it = 0;
    for (it = 1; it <= max_iter; it++) {
        wp[0] = (-25.0 * w[0] + 48.0 * w[1] - 36.0 * w[2] + 16.0 * w[3] - 3.0 * w[4]) /
                (12.0 * h);
        wp[1] =
            (-3.0 * w[0] - 10.0 * w[1] + 18.0 * w[2] - 6.0 * w[3] + w[4]) / (12.0 * h);
        for (Py_ssize_t i = 2; i < n - 2; i++) {
            wp[i] =
                (w[i - 2] - 8.0 * w[i - 1] + 8.0 * w[i + 1] - w[i + 2]) / (12.0 * h);
        }
        wp[n - 2] = (3.0 * w[n - 1] + 10.0 * w[n - 2] - 18.0 * w[n - 3] +
                     6.0 * w[n - 4] - w[n - 5]) /
                    (12.0 * h);
        wp[n - 1] = (25.0 * w[n - 1] - 48.0 * w[n - 2] + 36.0 * w[n - 3] -
                     16.0 * w[n - 4] + 3.0 * w[n - 5]) /
                    (12.0 * h);
        double scale = 0.0, change = 0.0;
        for (Py_ssize_t i = 0; i < n; i++) {
            double Pv = up[i] + Ap[i] * w[i] * w[i] - 2.0 * A[i] * w[i] * asp[i];
            wn[i] = Pv * (asp[i] + wp[i]) / (2.0 * A[i]);
            if (!isfinite(wn[i])) {
                rel = INFINITY;
                goto done;
            }
            if (fabs(wn[i]) > scale)
                scale = fabs(wn[i]);
            if (fabs(wn[i] - w[i]) > change)
                change = fabs(wn[i] - w[i]);
        }
        rel = change / fmax(scale, 1e-300);
        double *tmp = w;
        w = wn;
        wn = tmp;
        if (rel < tol)
            break;
    }
    if (it > max_iter)
        it = max_iter;
done: {
    PyObject *out = PyList_New(n);
    if (out == NULL)
        goto fail;
    for (Py_ssize_t i = 0; i < n; i++) {
        PyObject *v = PyFloat_FromDouble(w[i]);
        if (v == NULL) {
            Py_DECREF(out);
            goto fail;
        }
        PyList_SET_ITEM(out, i, v);
    }
    PyMem_Free(b);
    PyMem_Free(A);
    PyMem_Free(Ap);
    PyMem_Free(asp);
    PyMem_Free(up);
    PyMem_Free(w);
    PyMem_Free(wp);
    PyMem_Free(wn);
    return Py_BuildValue("Nid", out, it, rel);
}
fail:
    Py_XDECREF(grid);
    PyMem_Free(b);
    PyMem_Free(A);
    PyMem_Free(Ap);
    PyMem_Free(asp);
    PyMem_Free(up);
    PyMem_Free(w);
    PyMem_Free(wp);
    PyMem_Free(wn);
    return NULL;
}

/* solve_small, the two loss-field callbacks, irk2_evaluate and irk2_step
 * moved verbatim to src/c/spong_gauss2.c (spong/spong_gauss2.h): the
 * compute backend is a self-contained C99 library and the Python extension
 * is one adapter over it.  The names below keep every call site unchanged. */
#define irk2_step(ctx, fj, z, h, order, out)                                           \
    spong_irk2_step((void *)(ctx), (fj), (z), (h), (order), (out))

/* A plain-array view of a Kernel's coefficients for the library field. */
static spong_field kernel_field(const Kernel *k) {
    spong_field f;
    f.A = k->a;
    f.nA = (size_t)k->na;
    f.Ap = k->ap;
    f.nAp = (size_t)k->nap;
    f.App = k->app;
    f.nApp = (size_t)k->napp;
    f.B = k->b;
    f.nB = (size_t)k->nb;
    f.Bp = k->bp;
    f.nBp = (size_t)k->nbp;
    f.Bpp = k->bpp;
    f.nBpp = (size_t)k->nbpp;
    f.N = k->n;
    f.nN = (size_t)k->nn;
    f.Np = k->np;
    f.nNp = (size_t)k->nnp;
    f.C = 0.0;
    return f;
}

#include "spong/spong_section.h"
static PyObject *Kernel_section_trace(Kernel *self,PyObject *args) {
    double a,b,level,C,step;int direction;unsigned cap;
    if(!PyArg_ParseTuple(args,"ddidddI",&a,&b,&direction,&level,&C,&step,&cap))return NULL;
    if(!cap||cap>4000000){PyErr_SetString(PyExc_ValueError,"invalid section capacity");return NULL;}
    double *points=PyMem_Calloc(2*((size_t)cap+1),sizeof(double));if(!points)return PyErr_NoMemory();
    spong_field f=kernel_field(self);f.C=C;double start[2]={a,b};
    spong_section_policy p=spong_section_default_policy(step,cap);spong_section_result r;
    spong_section_trace(&f,start,direction,level,&p,points,(size_t)cap+1,&r);
    PyObject *rows=PyList_New(r.count);
    if(!rows){PyMem_Free(points);return NULL;}
    for(size_t i=0;i<r.count;i++) {
        PyObject *row=Py_BuildValue("dd",points[2*i],points[2*i+1]);
        if(!row){Py_DECREF(rows);PyMem_Free(points);return NULL;}PyList_SET_ITEM(rows,i,row);
    }
    PyMem_Free(points);
    return Py_BuildValue("{s:i,s:s,s:N,s:d,s:d,s:d,s:I,s:I}","status",r.status,
        "reason",r.reason,"points",rows,"loss_residual",r.loss_residual,
        "loss_roundoff_scale",r.loss_roundoff_scale,"max_step_error",r.max_step_error,
        "rejected_steps",r.rejected_steps,"refinements",r.refinements);
}

static PyObject *Kernel_normalized_step(Kernel *self, PyObject *args) {
    double a, b, h;
    int order = 6;
    if (!PyArg_ParseTuple(args, "ddd|i", &a, &b, &h, &order))
        return NULL;
    if (order != 4 && order != 6 && order != 8) {
        PyErr_SetString(PyExc_ValueError, "order must be 4, 6, or 8");
        return NULL;
    }
    double z[2] = {a, b}, out[2];
    spong_field field = kernel_field(self);
    if (!spong_normalized_step(&field, z, h, order, out)) {
        return Py_BuildValue("dd", NAN, NAN);
    }
    return Py_BuildValue("dd", out[0], out[1]);
}

static PyObject *Kernel_potential_step(Kernel *self, PyObject *args) {
    double a, b, h;
    int order = 6;
    if (!PyArg_ParseTuple(args, "ddd|i", &a, &b, &h, &order))
        return NULL;
    if (order != 4 && order != 6 && order != 8) {
        PyErr_SetString(PyExc_ValueError, "order must be 4, 6, or 8");
        return NULL;
    }
    double z[2] = {a, b}, out[2];
    spong_field field = kernel_field(self);
    if (!spong_potential_step(&field, z, h, order, out))
        return Py_BuildValue("dd", NAN, NAN);
    return Py_BuildValue("dd", out[0], out[1]);
}

static PyObject *Kernel_normalized_step_clock(Kernel *self, PyObject *args) {
    double a, b, h;
    int order = 6;
    if (!PyArg_ParseTuple(args, "ddd|i", &a, &b, &h, &order))
        return NULL;
    if (order != 4 && order != 6 && order != 8) {
        PyErr_SetString(PyExc_ValueError, "order must be 4, 6, or 8");
        return NULL;
    }
    double z[2] = {a, b}, out[2], tau;
    spong_field field = kernel_field(self);
    if (!spong_normalized_step_clock(&field, z, h, order, out, &tau))
        return Py_BuildValue("ddd", NAN, NAN, NAN);
    return Py_BuildValue("ddd", out[0], out[1], tau);
}

static PyObject *Kernel_potential_step_clock(Kernel *self, PyObject *args) {
    double a, b, h;
    int order = 6;
    if (!PyArg_ParseTuple(args, "ddd|i", &a, &b, &h, &order))
        return NULL;
    if (order != 4 && order != 6 && order != 8) {
        PyErr_SetString(PyExc_ValueError, "order must be 4, 6, or 8");
        return NULL;
    }
    double z[2] = {a, b}, out[2], tau;
    spong_field field = kernel_field(self);
    if (!spong_potential_step_clock(&field, z, h, order, out, &tau))
        return Py_BuildValue("ddd", NAN, NAN, NAN);
    return Py_BuildValue("ddd", out[0], out[1], tau);
}

/* Loss, gradient and Hessian by the library's Horner kernels -- the SAME
 * arithmetic the native steps and segments use.  The Python oracle loops
 * evaluate through these so that parity compares loop logic, not
 * evaluators (the model's range-guarded evaluation differs by ulps for
 * |b| > 32). */
static PyObject *Kernel_loss(Kernel *self, PyObject *args) {
    double a, b, C;
    if (!PyArg_ParseTuple(args, "ddd", &a, &b, &C))
        return NULL;
    spong_field field = kernel_field(self);
    field.C = C;
    return PyFloat_FromDouble(spong_field_loss(&field, a, b));
}

static PyObject *Kernel_gradient(Kernel *self, PyObject *args) {
    double a, b, g[2];
    if (!PyArg_ParseTuple(args, "dd", &a, &b))
        return NULL;
    spong_field field = kernel_field(self);
    spong_field_gradient(&field, a, b, g);
    return Py_BuildValue("dd", g[0], g[1]);
}

static PyObject *Kernel_hessian(Kernel *self, PyObject *args) {
    double a, b, H[2][2];
    if (!PyArg_ParseTuple(args, "dd", &a, &b))
        return NULL;
    spong_field field = kernel_field(self);
    spong_field_hessian(&field, a, b, H);
    return Py_BuildValue("ddd", H[0][0], H[0][1], H[1][1]);
}

static void LocalKernel_dealloc(LocalKernel *self) {
    for (int d = 0; d < 2; d++) {
        if (self->c[d] != NULL)
            for (int r = 0; r < self->rows[d]; r++)
                PyMem_Free(self->c[d][r]);
        PyMem_Free(self->c[d]);
        PyMem_Free(self->n[d]);
    }
    Py_TYPE(self)->tp_free((PyObject *)self);
}

static int LocalKernel_init(LocalKernel *self, PyObject *args, PyObject *kwds) {
    PyObject *grad;
    static char *kwlist[] = {"grad", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "O", kwlist, &grad))
        return -1;
    PyObject *comps = PySequence_Fast(grad, "grad must have two components");
    if (comps == NULL)
        return -1;
    if (PySequence_Fast_GET_SIZE(comps) != 2) {
        Py_DECREF(comps);
        PyErr_SetString(PyExc_ValueError, "grad must have two components");
        return -1;
    }
    PyObject **ci = PySequence_Fast_ITEMS(comps);
    for (int d = 0; d < 2; d++) {
        PyObject *rows = PySequence_Fast(ci[d], "component must contain rows");
        if (rows == NULL) {
            Py_DECREF(comps);
            return -1;
        }
        Py_ssize_t nr = PySequence_Fast_GET_SIZE(rows);
        if (nr < 1 || nr > INT_MAX) {
            Py_DECREF(rows);
            Py_DECREF(comps);
            PyErr_SetString(PyExc_ValueError, "invalid local jet row count");
            return -1;
        }
        self->c[d] = PyMem_Calloc((size_t)nr, sizeof(*self->c[d]));
        self->n[d] = PyMem_Calloc((size_t)nr, sizeof(*self->n[d]));
        if (self->c[d] == NULL || self->n[d] == NULL) {
            Py_DECREF(rows);
            Py_DECREF(comps);
            PyErr_NoMemory();
            return -1;
        }
        self->rows[d] = (int)nr;
        PyObject **ri = PySequence_Fast_ITEMS(rows);
        for (Py_ssize_t r = 0; r < nr; r++) {
            Py_ssize_t len = 0;
            if (copy_seq(ri[r], &self->c[d][r], &len) < 0) {
                Py_DECREF(rows);
                Py_DECREF(comps);
                return -1;
            }
            self->n[d][r] = (size_t)len;
        }
        Py_DECREF(rows);
        self->jet.c[d] = (const double *const *)self->c[d];
        self->jet.n[d] = self->n[d];
        self->jet.rows[d] = self->rows[d];
    }
    Py_DECREF(comps);
    return 0;
}

/* The centered polynomial now lives in the library (spong_jet_poly);
 * the remaining callers below -- the curve field and the graph fixed
 * point, whose scalar GL steppers have not moved yet -- reach it through
 * the adapter's jet view. */
#define local_poly(k, z, g, H) spong_jet_poly(&(k)->jet, (z), (g), (H))

typedef struct {
    LocalKernel *kernel;
    int independent;
} LocalCurveContext;

static double local_curve_fj(void *opaque, double x, double y, double *jac) {
    LocalCurveContext *ctx = (LocalCurveContext *)opaque;
    int i = ctx->independent, d = 1 - i;
    double z[2], g[2], H[2][2];
    z[i] = x;
    z[d] = y;
    local_poly(ctx->kernel, z, g, jac == NULL ? NULL : H);
    if (!isfinite(g[i]) || !isfinite(g[d]) || fabs(g[i]) < 1e-300)
        return NAN;
    if (jac != NULL)
        *jac = (H[d][d] * g[i] - g[d] * H[i][d]) / (g[i] * g[i]);
    return g[d] / g[i];
}

static PyObject *LocalKernel_gradient(LocalKernel *self, PyObject *args) {
    double z[2], g[2];
    if (!PyArg_ParseTuple(args, "dd", &z[0], &z[1]))
        return NULL;
    local_poly(self, z, g, NULL);
    return Py_BuildValue("dd", g[0], g[1]);
}

static PyObject *LocalKernel_normalized_step(LocalKernel *self, PyObject *args) {
    double z[2], h, out[2];
    int order = 6;
    if (!PyArg_ParseTuple(args, "ddd|i", &z[0], &z[1], &h, &order))
        return NULL;
    if (order != 4 && order != 6 && order != 8) {
        PyErr_SetString(PyExc_ValueError, "order must be 4, 6, or 8");
        return NULL;
    }
    if (!spong_jet_normalized_step(&self->jet, z, h, order, out))
        return Py_BuildValue("dd", NAN, NAN);
    return Py_BuildValue("dd", out[0], out[1]);
}

static PyObject *LocalKernel_raw_step(LocalKernel *self, PyObject *args) {
    double z[2], h, out[2];
    int order = 6;
    if (!PyArg_ParseTuple(args, "ddd|i", &z[0], &z[1], &h, &order))
        return NULL;
    if (order != 4 && order != 6 && order != 8) {
        PyErr_SetString(PyExc_ValueError, "order must be 4, 6, or 8");
        return NULL;
    }
    if (!spong_jet_raw_step(&self->jet, z, h, order, out))
        return Py_BuildValue("dd", NAN, NAN);
    return Py_BuildValue("dd", out[0], out[1]);
}

/* The centered potential by the library's exact evaluator -- the same
 * arithmetic the centered arrival uses.  LocalJet.potential dispatches
 * here when the kernel is present (shared-arithmetic doctrine). */
static PyObject *LocalKernel_potential(LocalKernel *self, PyObject *args) {
    double da, db;
    if (!PyArg_ParseTuple(args, "dd", &da, &db))
        return NULL;
    return PyFloat_FromDouble(spong_jet_potential(&self->jet, da, db));
}

static PyObject *LocalKernel_curve_step(LocalKernel *self, PyObject *args) {
    double x, y, h;
    int independent, order = 6;
    if (!PyArg_ParseTuple(args, "dddi|i", &x, &y, &h, &independent, &order))
        return NULL;
    if ((independent != 0 && independent != 1) || (order != 4 && order != 6)) {
        PyErr_SetString(PyExc_ValueError,
                        "independent must be 0 or 1 and order must be 4 or 6");
        return NULL;
    }
    LocalCurveContext ctx = {self, independent};
    /* No floor for the jet chart yet: the old absolute test applies, as
     * before, until its running-error bound is written. */
    double out = order == 6 ? gl6_step(&ctx, local_curve_fj, NULL, x, y, h)
                            : gl4_step(&ctx, local_curve_fj, NULL, x, y, h);
    return PyFloat_FromDouble(out);
}

static PyObject *LocalKernel_graph_fixed_point(LocalKernel *self, PyObject *args) {
    PyObject *grid_obj, *frame_obj;
    double lu, ls, tol = 1e-13;
    int max_iter = 80;
    if (!PyArg_ParseTuple(args, "OOdd|di", &grid_obj, &frame_obj, &lu, &ls, &tol,
                          &max_iter))
        return NULL;
    if (!(lu * ls < 0.0) || !(tol > 0.0) || max_iter < 1) {
        PyErr_SetString(PyExc_ValueError,
                        "graph and transverse eigenvalues must have opposite signs");
        return NULL;
    }
    PyObject *grid = PySequence_Fast(grid_obj, "u_grid must be a sequence");
    PyObject *frame = PySequence_Fast(frame_obj, "frame must have four entries");
    if (grid == NULL || frame == NULL) {
        Py_XDECREF(grid);
        Py_XDECREF(frame);
        return NULL;
    }
    Py_ssize_t n = PySequence_Fast_GET_SIZE(grid);
    if (n < 5 || PySequence_Fast_GET_SIZE(frame) != 4) {
        Py_DECREF(grid);
        Py_DECREF(frame);
        PyErr_SetString(PyExc_ValueError,
                        "need at least five grid points and a 2x2 frame");
        return NULL;
    }
    double V[4];
    PyObject **fi = PySequence_Fast_ITEMS(frame);
    for (int i = 0; i < 4; i++) {
        V[i] = PyFloat_AsDouble(fi[i]);
        if (PyErr_Occurred()) {
            Py_DECREF(grid);
            Py_DECREF(frame);
            return NULL;
        }
    }
    Py_DECREF(frame);
    double *u = PyMem_Malloc((size_t)n * sizeof(double));
    double *f = PyMem_Calloc((size_t)n, sizeof(double));
    double *fp = PyMem_Malloc((size_t)n * sizeof(double));
    double *fn = PyMem_Malloc((size_t)n * sizeof(double));
    if (!u || !f || !fp || !fn) {
        PyMem_Free(u);
        PyMem_Free(f);
        PyMem_Free(fp);
        PyMem_Free(fn);
        Py_DECREF(grid);
        return PyErr_NoMemory();
    }
    PyObject **gi = PySequence_Fast_ITEMS(grid);
    for (Py_ssize_t i = 0; i < n; i++) {
        u[i] = PyFloat_AsDouble(gi[i]);
        if (PyErr_Occurred())
            goto graph_fail;
    }
    Py_DECREF(grid);
    grid = NULL;
    double h = u[1] - u[0];
    if (!isfinite(h) || h == 0.0) {
        PyErr_SetString(PyExc_ValueError, "grid spacing must be nonzero");
        goto graph_fail;
    }
    for (Py_ssize_t i = 1; i < n - 1; i++)
        if (fabs((u[i + 1] - u[i]) - h) > 1e-12 * fabs(h)) {
            PyErr_SetString(PyExc_ValueError, "grid must be uniform");
            goto graph_fail;
        }

    double rel = INFINITY;
    int it;
    for (it = 1; it <= max_iter; it++) {
        fp[0] = (-25 * f[0] + 48 * f[1] - 36 * f[2] + 16 * f[3] - 3 * f[4]) / (12 * h);
        fp[1] = (-3 * f[0] - 10 * f[1] + 18 * f[2] - 6 * f[3] + f[4]) / (12 * h);
        for (Py_ssize_t i = 2; i < n - 2; i++)
            fp[i] = (f[i - 2] - 8 * f[i - 1] + 8 * f[i + 1] - f[i + 2]) / (12 * h);
        fp[n - 2] =
            (3 * f[n - 1] + 10 * f[n - 2] - 18 * f[n - 3] + 6 * f[n - 4] - f[n - 5]) /
            (12 * h);
        fp[n - 1] = (25 * f[n - 1] - 48 * f[n - 2] + 36 * f[n - 3] - 16 * f[n - 4] +
                     3 * f[n - 5]) /
                    (12 * h);
        double scale = 0.0, change = 0.0;
        for (Py_ssize_t i = 0; i < n; i++) {
            /* Columns of V are unstable and stable unit eigenvectors. */
            double z[2] = {V[0] * u[i] + V[1] * f[i], V[2] * u[i] + V[3] * f[i]};
            double g[2];
            local_poly(self, z, g, NULL);
            double vu = V[0] * g[0] + V[2] * g[1];
            double vs = V[1] * g[0] + V[3] * g[1];
            double Ru = vu - lu * u[i];
            double Rs = vs - ls * f[i];
            fn[i] = (fp[i] * (lu * u[i] + Ru) - Rs) / ls;
            if (i == 0)
                fn[i] = 0.0;
            if (!isfinite(fn[i])) {
                rel = INFINITY;
                goto graph_done;
            }
            scale = fmax(scale, fabs(fn[i]));
            change = fmax(change, fabs(fn[i] - f[i]));
        }
        rel = change / fmax(scale, 1e-300);
        double *tmp = f;
        f = fn;
        fn = tmp;
        if (rel < tol)
            break;
    }
    if (it > max_iter)
        it = max_iter;
graph_done: {
    PyObject *out = PyList_New(n);
    if (out == NULL)
        goto graph_fail;
    for (Py_ssize_t i = 0; i < n; i++) {
        PyObject *x = PyFloat_FromDouble(f[i]);
        if (x == NULL) {
            Py_DECREF(out);
            goto graph_fail;
        }
        PyList_SET_ITEM(out, i, x);
    }
    PyMem_Free(u);
    PyMem_Free(f);
    PyMem_Free(fp);
    PyMem_Free(fn);
    return Py_BuildValue("Nid", out, it, rel);
}
graph_fail:
    Py_XDECREF(grid);
    PyMem_Free(u);
    PyMem_Free(f);
    PyMem_Free(fp);
    PyMem_Free(fn);
    return NULL;
}

static PyObject *LocalKernel_graph_transform(LocalKernel *self, PyObject *args) {
    PyObject *grid_obj, *frame_obj, *f_obj;
    double lu, ls;
    if (!PyArg_ParseTuple(args, "OOddO", &grid_obj, &frame_obj, &lu, &ls, &f_obj))
        return NULL;
    PyObject *grid = PySequence_Fast(grid_obj, "u_grid must be a sequence");
    PyObject *frame = PySequence_Fast(frame_obj, "frame must have four entries");
    PyObject *fs = PySequence_Fast(f_obj, "graph must be a sequence");
    if (!grid || !frame || !fs) {
        Py_XDECREF(grid);
        Py_XDECREF(frame);
        Py_XDECREF(fs);
        return NULL;
    }
    Py_ssize_t n = PySequence_Fast_GET_SIZE(grid);
    if (n < 5 || PySequence_Fast_GET_SIZE(fs) != n ||
        PySequence_Fast_GET_SIZE(frame) != 4) {
        Py_DECREF(grid);
        Py_DECREF(frame);
        Py_DECREF(fs);
        PyErr_SetString(PyExc_ValueError, "incompatible graph transform inputs");
        return NULL;
    }
    double V[4], *u = PyMem_Malloc((size_t)n * sizeof(double));
    double *f = PyMem_Malloc((size_t)n * sizeof(double));
    double *fp = PyMem_Malloc((size_t)n * sizeof(double));
    if (!u || !f || !fp) {
        PyMem_Free(u);
        PyMem_Free(f);
        PyMem_Free(fp);
        Py_DECREF(grid);
        Py_DECREF(frame);
        Py_DECREF(fs);
        return PyErr_NoMemory();
    }
    PyObject **vi = PySequence_Fast_ITEMS(frame);
    for (int j = 0; j < 4; j++)
        V[j] = PyFloat_AsDouble(vi[j]);
    PyObject **ui = PySequence_Fast_ITEMS(grid);
    PyObject **xi = PySequence_Fast_ITEMS(fs);
    for (Py_ssize_t i = 0; i < n; i++) {
        u[i] = PyFloat_AsDouble(ui[i]);
        f[i] = PyFloat_AsDouble(xi[i]);
    }
    Py_DECREF(grid);
    Py_DECREF(frame);
    Py_DECREF(fs);
    if (PyErr_Occurred())
        goto transform_fail;
    double h = u[1] - u[0];
    fp[0] = (-25 * f[0] + 48 * f[1] - 36 * f[2] + 16 * f[3] - 3 * f[4]) / (12 * h);
    fp[1] = (-3 * f[0] - 10 * f[1] + 18 * f[2] - 6 * f[3] + f[4]) / (12 * h);
    for (Py_ssize_t i = 2; i < n - 2; i++)
        fp[i] = (f[i - 2] - 8 * f[i - 1] + 8 * f[i + 1] - f[i + 2]) / (12 * h);
    fp[n - 2] =
        (3 * f[n - 1] + 10 * f[n - 2] - 18 * f[n - 3] + 6 * f[n - 4] - f[n - 5]) /
        (12 * h);
    fp[n - 1] =
        (25 * f[n - 1] - 48 * f[n - 2] + 36 * f[n - 3] - 16 * f[n - 4] + 3 * f[n - 5]) /
        (12 * h);
    PyObject *out = PyList_New(n);
    if (out == NULL)
        goto transform_fail;
    for (Py_ssize_t i = 0; i < n; i++) {
        double z[2] = {V[0] * u[i] + V[1] * f[i], V[2] * u[i] + V[3] * f[i]}, g[2];
        local_poly(self, z, g, NULL);
        double vu = V[0] * g[0] + V[2] * g[1];
        double vs = V[1] * g[0] + V[3] * g[1];
        double Ru = vu - lu * u[i], Rs = vs - ls * f[i];
        double value = i == 0 ? 0.0 : (fp[i] * (lu * u[i] + Ru) - Rs) / ls;
        PyObject *x = PyFloat_FromDouble(value);
        if (x == NULL) {
            Py_DECREF(out);
            goto transform_fail;
        }
        PyList_SET_ITEM(out, i, x);
    }
    PyMem_Free(u);
    PyMem_Free(f);
    PyMem_Free(fp);
    return out;
transform_fail:
    PyMem_Free(u);
    PyMem_Free(f);
    PyMem_Free(fp);
    return NULL;
}

static PyObject *LocalKernel_poincare_graph(LocalKernel *self, PyObject *args) {
    PyObject *frame_obj, *map_obj;
    double ld, lt, alpha0, alpha1, tol = 1e-12;
    int sign, n, max_iter = 80;
    if (!PyArg_ParseTuple(args, "OOddddii|di", &frame_obj, &map_obj, &ld, &lt, &alpha0,
                          &alpha1, &sign, &n, &tol, &max_iter))
        return NULL;
    if (!(alpha0 > 0 && alpha1 > alpha0) || (sign != -1 && sign != 1) || n < 5 ||
        max_iter < 1 || !(ld * lt < 0)) {
        PyErr_SetString(PyExc_ValueError, "invalid Poincare graph parameters");
        return NULL;
    }
    double V[4], M[6];
    PyObject *fr = PySequence_Fast(frame_obj, "frame needs four entries");
    PyObject *mp = PySequence_Fast(map_obj, "map needs six entries");
    if (!fr || !mp || PySequence_Fast_GET_SIZE(fr) != 4 ||
        PySequence_Fast_GET_SIZE(mp) != 6) {
        Py_XDECREF(fr);
        Py_XDECREF(mp);
        PyErr_SetString(PyExc_ValueError, "frame/map size mismatch");
        return NULL;
    }
    for (int i = 0; i < 4; i++)
        V[i] = PyFloat_AsDouble(PySequence_Fast_ITEMS(fr)[i]);
    for (int i = 0; i < 6; i++)
        M[i] = PyFloat_AsDouble(PySequence_Fast_ITEMS(mp)[i]);
    Py_DECREF(fr);
    Py_DECREF(mp);
    if (PyErr_Occurred())
        return NULL;
    double *x = PyMem_Malloc((size_t)n * sizeof(double));
    double *h = PyMem_Malloc((size_t)n * sizeof(double));
    if (!x || !h) {
        PyMem_Free(x);
        PyMem_Free(h);
        return PyErr_NoMemory();
    }
    spong_poincare_graph_result proposal;
    /* Doubles, a read-only jet and buffers owned by this call: no Python object. */
    int status;
    Py_BEGIN_ALLOW_THREADS status =
        spong_poincare_graph_proposal(&self->jet, V, M, ld, lt, alpha0, alpha1,
                                      sign, (size_t)n, tol, (size_t)max_iter,
                                      x, h, &proposal);
    Py_END_ALLOW_THREADS
    if (status == -2) {
        PyMem_Free(x);
        PyMem_Free(h);
        return PyErr_NoMemory();
    }
    if (status != 0) {
        PyMem_Free(x);
        PyMem_Free(h);
        PyErr_SetString(PyExc_ValueError, "invalid Poincare graph parameters");
        return NULL;
    }
    PyObject *xo = PyList_New(n), *ho = PyList_New(n);
    if (!xo || !ho) {
        Py_XDECREF(xo);
        Py_XDECREF(ho);
        goto pg_fail;
    }
    for (int i = 0; i < n; i++) {
        PyObject *a = PyFloat_FromDouble(x[i]), *b = PyFloat_FromDouble(h[i]);
        if (!a || !b) {
            Py_XDECREF(a);
            Py_XDECREF(b);
            Py_DECREF(xo);
            Py_DECREF(ho);
            goto pg_fail;
        }
        PyList_SET_ITEM(xo, i, a);
        PyList_SET_ITEM(ho, i, b);
    }
    PyMem_Free(x);
    PyMem_Free(h);
    return Py_BuildValue("NNid", xo, ho, (int)proposal.iterations,
                         proposal.relative_change);
pg_fail:
    PyMem_Free(x);
    PyMem_Free(h);
    return NULL;
}

static PyMethodDef LocalKernel_methods[] = {
    {"gradient", (PyCFunction)LocalKernel_gradient, METH_VARARGS,
     "Evaluate the centered finite gradient jet."},
    {"normalized_step", (PyCFunction)LocalKernel_normalized_step, METH_VARARGS,
     "One centered normalized-gradient GL4, GL6, or GL8 step."},
    {"raw_step", (PyCFunction)LocalKernel_raw_step, METH_VARARGS,
     "One centered unnormalized-gradient GL4, GL6, or GL8 step."},
    {"potential", (PyCFunction)LocalKernel_potential, METH_VARARGS,
     "The centered potential difference (exact evaluator)."},
    {"curve_step", (PyCFunction)LocalKernel_curve_step, METH_VARARGS,
     "One centered integral-curve graph GL4 or GL6 step."},
    {"graph_fixed_point", (PyCFunction)LocalKernel_graph_fixed_point, METH_VARARGS,
     "Hadamard invariant graph in the Hessian eigenframe."},
    {"graph_transform", (PyCFunction)LocalKernel_graph_transform, METH_VARARGS,
     "One Hadamard graph-transform iteration."},
    {"poincare_graph", (PyCFunction)LocalKernel_poincare_graph, METH_VARARGS,
     "Poincare-conditioned integrating-factor graph fixed point."},
    {NULL, NULL, 0, NULL}};

static PyObject *Kernel_curve_diagnostics(Kernel *self, PyObject *args) {
    PyObject *curve;
    double digit_budget = 1e3;
    Py_ssize_t start = 1;
    if (!PyArg_ParseTuple(args, "O|dn", &curve, &digit_budget, &start))
        return NULL;
    Py_buffer view = {0};
    if (contact_buffer(curve, &view) < 0)
        return NULL;
    if (start < 1)
        start = 1;
    spong_curve_diagnostics_result result;
    int status = spong_curve_diagnostics(
        self->a, (size_t)self->na, self->ap, (size_t)self->nap, self->b,
        (size_t)self->nb, self->bp, (size_t)self->nbp, (const double *)view.buf,
        (size_t)view.shape[0], (size_t)start, digit_budget, &result);
    PyBuffer_Release(&view);
    if (status != 0) {
        PyErr_SetString(PyExc_ValueError, "invalid curve diagnostics input");
        return NULL;
    }
    return Py_BuildValue(
        "dKKd", result.angle_energy, (unsigned long long)result.angle_resolved,
        (unsigned long long)result.angle_unresolved, result.backbone_residual);
}

static PyTypeObject LocalKernelType = {
    PyVarObject_HEAD_INIT(NULL, 0).tp_name = "spong._native.LocalKernel",
    .tp_basicsize = sizeof(LocalKernel),
    .tp_dealloc = (destructor)LocalKernel_dealloc,
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Native centered critical-point jet kernel.",
    .tp_methods = LocalKernel_methods,
    .tp_init = (initproc)LocalKernel_init,
    .tp_new = PyType_GenericNew,
};

static PyMethodDef Kernel_methods[] = {
    {"slow_step", (PyCFunction)Kernel_slow_step, METH_VARARGS,
     "One scalar GL6 slow-chart step (the default)."},
    {"fast_step", (PyCFunction)Kernel_fast_step, METH_VARARGS,
     "One scalar GL6 fast-chart step (the default)."},
    {"slow_step_gl4", (PyCFunction)Kernel_slow_step_gl4, METH_VARARGS,
     "One scalar GL4 slow-chart step (kept for parity tests)."},
    {"fast_step_gl4", (PyCFunction)Kernel_fast_step_gl4, METH_VARARGS,
     "One scalar GL4 fast-chart step (kept for parity tests)."},
    {"velocities", (PyCFunction)Kernel_velocities, METH_VARARGS,
     "Descent velocities in the deviation chart."},
    {"slow_fixed_point", (PyCFunction)Kernel_slow_fixed_point, METH_VARARGS,
     "Hadamard graph transform on a uniform grid."},
    {"section_trace", (PyCFunction)Kernel_section_trace, METH_VARARGS, "Native conditioned loss-section trace."},
    {"normalized_step", (PyCFunction)Kernel_normalized_step, METH_VARARGS,
     "One 2D normalized-gradient ascent step by GL4, GL6, or GL8."},
    {"potential_step", (PyCFunction)Kernel_potential_step, METH_VARARGS,
     "One constant-potential-rate Gauss step on the loss field."},
    {"normalized_step_clock", (PyCFunction)Kernel_normalized_step_clock, METH_VARARGS,
     "One normalized-gradient step and its stage-quadrature proper time."},
    {"potential_step_clock", (PyCFunction)Kernel_potential_step_clock, METH_VARARGS,
     "One potential-rate step and its stage-quadrature proper time."},
    {"loss", (PyCFunction)Kernel_loss, METH_VARARGS,
     "L(a, b) with the given C, by the library's Horner kernels."},
    {"gradient", (PyCFunction)Kernel_gradient, METH_VARARGS,
     "grad L(a, b) by the library's Horner kernels."},
    {"hessian", (PyCFunction)Kernel_hessian, METH_VARARGS,
     "(H11, H12, H22) at (a, b) by the library's Horner kernels."},
    {"curve_diagnostics", (PyCFunction)Kernel_curve_diagnostics, METH_VARARGS,
     "Batched angle-energy and backbone-tail certificates."},
    {NULL, NULL, 0, NULL}};

static PyObject *native_resolution_preflight(PyObject *self, PyObject *args) {
    (void)self;
    spong_morse_analysis analysis;
    spong_resolution_policy policy;
    unsigned int enabled;
    if (!PyArg_ParseTuple(
            args, "ppppdpdpdIddd", &analysis.exact_morse, &analysis.A_positive,
            &analysis.critical_coordinates_binary64_distinct,
            &analysis.has_root_collision_margin,
            &analysis.root_collision_margin_log2_eps,
            &analysis.has_hessian_relative_nonsingularity,
            &analysis.min_hessian_relative_nonsingularity,
            &analysis.has_gamma_target_product, &analysis.max_gamma_target_product_log2,
            &enabled, &policy.min_root_collision_margin_log2_eps,
            &policy.max_hessian_condition_loss_bits,
            &policy.max_gamma_target_product_log2))
        return NULL;
    policy.enabled = (uint32_t)enabled;
    spong_resolution_result out;
    if (spong_resolution_preflight(&analysis, &policy, &out) != 0) {
        PyErr_SetString(PyExc_RuntimeError, "native resolution preflight failed");
        return NULL;
    }
    return Py_BuildValue("iiI", (int)out.status, (int)out.primary_reason,
                         (unsigned int)out.reason_mask);
}

static PyObject *native_resolution_finalize(PyObject *self, PyObject *args) {
    (void)self;
    int certified, branch_aborted;
    if (!PyArg_ParseTuple(args, "pp", &certified, &branch_aborted))
        return NULL;
    spong_resolution_result out;
    if (spong_resolution_finalize(certified, branch_aborted, &out) != 0) {
        PyErr_SetString(PyExc_RuntimeError, "native resolution finalize failed");
        return NULL;
    }
    return Py_BuildValue("iiI", (int)out.status, (int)out.primary_reason,
                         (unsigned int)out.reason_mask);
}

static PyObject *native_topology_decide(PyObject *self, PyObject *args) {
    (void)self;
    spong_topology_analysis analysis;
    unsigned long long value[12];
    int branch_aborted;
    PyObject *identities;
    if (!PyArg_ParseTuple(args, "KKKKKKKKKKKKpO", &value[0], &value[1], &value[2],
                          &value[3], &value[4], &value[5], &value[6], &value[7],
                          &value[8], &value[9], &value[10], &value[11],
                          &branch_aborted, &identities))
        return NULL;
    analysis.saddle_count = (uint64_t)value[0];
    analysis.branch_count = (uint64_t)value[1];
    analysis.stable_count = (uint64_t)value[2];
    analysis.unstable_count = (uint64_t)value[3];
    analysis.segment_count = (uint64_t)value[4];
    analysis.segment_budget = (uint64_t)value[5];
    analysis.raw_event_count = (uint64_t)value[6];
    analysis.raw_event_budget = (uint64_t)value[7];
    analysis.forbidden_count = (uint64_t)value[8];
    analysis.ambiguous_count = (uint64_t)value[9];
    analysis.uncertified_unstable_ends = (uint64_t)value[10];
    analysis.uncertified_stable_tails = (uint64_t)value[11];
    analysis.branch_aborted = branch_aborted;
    PyObject *seq = PySequence_Fast(identities, "branch identities must be a sequence");
    if (seq == NULL) return NULL;
    Py_ssize_t count = PySequence_Fast_GET_SIZE(seq);
    if ((unsigned long long)count != value[1]) {
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError, "one identity is required per branch");
        return NULL;
    }
    spong_branch_identity *ids = PyMem_Calloc((size_t)count, sizeof(*ids));
    if (count && ids == NULL) { Py_DECREF(seq); return PyErr_NoMemory(); }
    for (Py_ssize_t i = 0; i < count; ++i) {
        unsigned long long saddle;
        int manifold, orientation;
        if (!PyArg_ParseTuple(PySequence_Fast_GET_ITEM(seq, i), "Kii",
                              &saddle, &manifold, &orientation)) {
            PyMem_Free(ids); Py_DECREF(seq); return NULL;
        }
        ids[i].saddle_index = (uint64_t)saddle;
        ids[i].manifold = manifold;
        ids[i].orientation = orientation;
    }
    Py_DECREF(seq);
    analysis.branch_identities = ids;
    spong_topology_result result;
    int rc = spong_topology_decide(&analysis, &result);
    PyMem_Free(ids);
    if (rc != 0) {
        PyErr_SetString(PyExc_ValueError, "invalid topology analysis");
        return NULL;
    }
    return Py_BuildValue("iiisKK", (int)result.certified, (int)result.audit_complete,
                         (int)result.branch_inventory_certified,
                         spong_topology_reason_name(result.primary_reason),
                         (unsigned long long)result.expected_stable,
                         (unsigned long long)result.expected_unstable);
}

static PyObject *native_sturm_analyze(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *coefficients;
    unsigned long long max_bits, max_coefficients, max_steps;
    if (!PyArg_ParseTuple(args, "OKKK", &coefficients, &max_bits, &max_coefficients,
                          &max_steps))
        return NULL;
    PyObject *seq =
        PySequence_Fast(coefficients, "coefficients must be a nonempty sequence");
    if (seq == NULL)
        return NULL;
    Py_ssize_t n = PySequence_Fast_GET_SIZE(seq);
    if (n < 1) {
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError, "coefficient sequence is empty");
        return NULL;
    }
    const char **text = (const char **)PyMem_Calloc((size_t)n, sizeof(char *));
    PyObject **owned = (PyObject **)PyMem_Calloc((size_t)n, sizeof(PyObject *));
    if (text == NULL || owned == NULL) {
        PyMem_Free(text);
        PyMem_Free(owned);
        Py_DECREF(seq);
        return PyErr_NoMemory();
    }
    PyObject **items = PySequence_Fast_ITEMS(seq);
    for (Py_ssize_t i = 0; i < n; ++i) {
        owned[i] = PyObject_Str(items[i]);
        if (owned[i] == NULL)
            goto exact_cleanup;
        text[i] = PyUnicode_AsUTF8(owned[i]);
        if (text[i] == NULL)
            goto exact_cleanup;
    }
    spong_exact_policy policy = {(uint64_t)max_bits, (uint64_t)max_coefficients,
                                 (uint64_t)max_steps};
    spong_sturm_analysis out;
    (void)spong_sturm_analyze_decimal(text, (size_t)n, &policy, &out);
    for (Py_ssize_t i = 0; i < n; ++i)
        Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_DECREF(seq);
    return Py_BuildValue(
        "{s:i,s:I,s:I,s:i,s:i,s:K,s:K,s:K,s:K}", "status", (int)out.status,
        "distinct_real_roots", (unsigned int)out.distinct_real_roots,
        "repeated_real_roots", (unsigned int)out.repeated_real_roots, "input_degree",
        (int)out.input_degree, "squarefree_degree", (int)out.squarefree_degree,
        "prs_steps", (unsigned long long)out.work.prs_steps, "chain_polynomials",
        (unsigned long long)out.work.chain_polynomials, "chain_coefficients",
        (unsigned long long)out.work.chain_coefficients, "peak_coefficient_bits",
        (unsigned long long)out.work.peak_coefficient_bits);

exact_cleanup:
    for (Py_ssize_t i = 0; i < n; ++i)
        Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_DECREF(seq);
    return NULL;
}

static PyObject *native_sturm_count_interval(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *coefficients, *lo_num, *lo_den, *hi_num, *hi_den;
    unsigned long long max_bits, max_coefficients, max_steps;
    if (!PyArg_ParseTuple(args, "OOOOOKKK", &coefficients, &lo_num, &lo_den, &hi_num,
                          &hi_den, &max_bits, &max_coefficients, &max_steps))
        return NULL;
    PyObject *seq =
        PySequence_Fast(coefficients, "coefficients must be a nonempty sequence");
    if (seq == NULL)
        return NULL;
    Py_ssize_t n = PySequence_Fast_GET_SIZE(seq);
    if (n < 1) {
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError, "coefficient sequence is empty");
        return NULL;
    }
    const char **text = (const char **)PyMem_Calloc((size_t)n, sizeof(char *));
    PyObject **owned = (PyObject **)PyMem_Calloc((size_t)n, sizeof(PyObject *));
    PyObject *bounds[4] = {NULL, NULL, NULL, NULL};
    if (text == NULL || owned == NULL) {
        PyMem_Free(text);
        PyMem_Free(owned);
        Py_DECREF(seq);
        return PyErr_NoMemory();
    }
    PyObject **items = PySequence_Fast_ITEMS(seq);
    for (Py_ssize_t i = 0; i < n; ++i) {
        owned[i] = PyObject_Str(items[i]);
        if (owned[i] == NULL)
            goto interval_cleanup;
        text[i] = PyUnicode_AsUTF8(owned[i]);
        if (text[i] == NULL)
            goto interval_cleanup;
    }
    PyObject *input_bounds[4] = {lo_num, lo_den, hi_num, hi_den};
    const char *bound_text[4] = {NULL, NULL, NULL, NULL};
    for (int i = 0; i < 4; ++i) {
        if (input_bounds[i] == Py_None)
            continue;
        bounds[i] = PyObject_Str(input_bounds[i]);
        if (bounds[i] == NULL)
            goto interval_cleanup;
        bound_text[i] = PyUnicode_AsUTF8(bounds[i]);
        if (bound_text[i] == NULL)
            goto interval_cleanup;
    }
    spong_exact_policy policy = {(uint64_t)max_bits, (uint64_t)max_coefficients,
                                 (uint64_t)max_steps};
    spong_sturm_analysis analysis;
    spong_sturm_plan *plan = NULL;
    uint32_t count = 0;
    int created =
        spong_sturm_plan_create_decimal(text, (size_t)n, &policy, &plan, &analysis);
    int counted = (created == 0)
                      ? spong_sturm_plan_count(plan, bound_text[0], bound_text[1],
                                               bound_text[2], bound_text[3], &count)
                      : -1;
    spong_sturm_plan_destroy(plan);
    for (int i = 0; i < 4; ++i)
        Py_XDECREF(bounds[i]);
    for (Py_ssize_t i = 0; i < n; ++i)
        Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_DECREF(seq);
    if (created == 0 && counted != 0) {
        PyErr_SetString(PyExc_ValueError, "invalid rational interval");
        return NULL;
    }
    return Py_BuildValue(
        "{s:i,s:I,s:K,s:K,s:K,s:K}", "status", (int)analysis.status, "count",
        (unsigned int)count, "prs_steps", (unsigned long long)analysis.work.prs_steps,
        "chain_polynomials", (unsigned long long)analysis.work.chain_polynomials,
        "chain_coefficients", (unsigned long long)analysis.work.chain_coefficients,
        "peak_coefficient_bits",
        (unsigned long long)analysis.work.peak_coefficient_bits);

interval_cleanup:
    for (int i = 0; i < 4; ++i)
        Py_XDECREF(bounds[i]);
    for (Py_ssize_t i = 0; i < n; ++i)
        Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_DECREF(seq);
    return NULL;
}

static void NativeSturmPlan_dealloc(NativeSturmPlan *self) {
    spong_sturm_plan_destroy(self->plan);
    self->plan = NULL;
    Py_TYPE(self)->tp_free((PyObject *)self);
}

static int NativeSturmPlan_init(NativeSturmPlan *self, PyObject *args, PyObject *kwds) {
    PyObject *coefficients;
    unsigned long long max_bits = 0, max_coefficients = 0, max_steps = 0;
    static char *kwlist[] = {"coefficients", "max_coefficient_bits",
                             "max_chain_coefficients", "max_prs_steps", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "O|KKK", kwlist, &coefficients,
                                     &max_bits, &max_coefficients, &max_steps))
        return -1;
    PyObject *seq =
        PySequence_Fast(coefficients, "coefficients must be a nonempty sequence");
    if (seq == NULL)
        return -1;
    Py_ssize_t n = PySequence_Fast_GET_SIZE(seq);
    if (n < 1) {
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError, "coefficient sequence is empty");
        return -1;
    }
    const char **text = (const char **)PyMem_Calloc((size_t)n, sizeof(char *));
    PyObject **owned = (PyObject **)PyMem_Calloc((size_t)n, sizeof(PyObject *));
    if (text == NULL || owned == NULL) {
        PyMem_Free(text);
        PyMem_Free(owned);
        Py_DECREF(seq);
        PyErr_NoMemory();
        return -1;
    }
    PyObject **items = PySequence_Fast_ITEMS(seq);
    int result = -1;
    for (Py_ssize_t i = 0; i < n; ++i) {
        owned[i] = PyObject_Str(items[i]);
        if (owned[i] == NULL)
            goto cleanup;
        text[i] = PyUnicode_AsUTF8(owned[i]);
        if (text[i] == NULL)
            goto cleanup;
    }
    spong_exact_policy policy = {(uint64_t)max_bits, (uint64_t)max_coefficients,
                                 (uint64_t)max_steps};
    spong_sturm_plan_destroy(self->plan);
    self->plan = NULL;
    /* Exact GMP work on decimal strings kept alive by owned[]. */
    int created;
    Py_BEGIN_ALLOW_THREADS created = spong_sturm_plan_create_decimal(
        text, (size_t)n, &policy, &self->plan, &self->analysis);
    Py_END_ALLOW_THREADS
    if (created != 0) {
        PyErr_Format(PyExc_ArithmeticError, "native Sturm plan refused with status %d",
                     (int)self->analysis.status);
        goto cleanup;
    }
    result = 0;
cleanup:
    for (Py_ssize_t i = 0; i < n; ++i)
        Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_DECREF(seq);
    return result;
}

static int rational_text(PyObject *value, PyObject **numerator, PyObject **denominator,
                         PyObject **numerator_text, PyObject **denominator_text,
                         const char **num, const char **den) {
    *numerator = *denominator = *numerator_text = *denominator_text = NULL;
    *num = *den = NULL;
    if (value == Py_None)
        return 0;
    *numerator = PyObject_GetAttrString(value, "numerator");
    *denominator = PyObject_GetAttrString(value, "denominator");
    if (*numerator == NULL || *denominator == NULL)
        return -1;
    *numerator_text = PyObject_Str(*numerator);
    *denominator_text = PyObject_Str(*denominator);
    if (*numerator_text == NULL || *denominator_text == NULL)
        return -1;
    *num = PyUnicode_AsUTF8(*numerator_text);
    *den = PyUnicode_AsUTF8(*denominator_text);
    return (*num != NULL && *den != NULL) ? 0 : -1;
}

static PyObject *NativeSturmPlan_count(NativeSturmPlan *self, PyObject *args) {
    PyObject *lower, *upper;
    if (!PyArg_ParseTuple(args, "OO", &lower, &upper))
        return NULL;
    PyObject *objects[8] = {NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL};
    const char *lo_num, *lo_den, *hi_num, *hi_den;
    if (rational_text(lower, &objects[0], &objects[1], &objects[2], &objects[3],
                      &lo_num, &lo_den) != 0 ||
        rational_text(upper, &objects[4], &objects[5], &objects[6], &objects[7],
                      &hi_num, &hi_den) != 0)
        goto cleanup;
    uint32_t count;
    if (spong_sturm_plan_count(self->plan, lo_num, lo_den, hi_num, hi_den, &count) !=
        0) {
        PyErr_SetString(PyExc_ValueError, "invalid rational interval");
        goto cleanup;
    }
    for (size_t i = 0; i < 8; ++i)
        Py_XDECREF(objects[i]);
    return PyLong_FromUnsignedLong((unsigned long)count);
cleanup:
    for (size_t i = 0; i < 8; ++i)
        Py_XDECREF(objects[i]);
    return NULL;
}

static PyObject *NativeSturmPlan_sign_at(NativeSturmPlan *self, PyObject *args) {
    PyObject *value;
    if (!PyArg_ParseTuple(args, "O", &value))
        return NULL;
    PyObject *objects[4] = {NULL, NULL, NULL, NULL};
    const char *num, *den;
    if (rational_text(value, &objects[0], &objects[1], &objects[2], &objects[3], &num,
                      &den) != 0)
        goto cleanup;
    int32_t sign;
    if (spong_sturm_plan_sign_at(self->plan, num, den, &sign) != 0) {
        PyErr_SetString(PyExc_ValueError, "invalid rational point");
        goto cleanup;
    }
    for (size_t i = 0; i < 4; ++i)
        Py_XDECREF(objects[i]);
    return PyLong_FromLong((long)sign);
cleanup:
    for (size_t i = 0; i < 4; ++i)
        Py_XDECREF(objects[i]);
    return NULL;
}

static PyObject *NativeSturmPlan_sign_polynomial_at_root(NativeSturmPlan *self,
                                                         PyObject *args,
                                                         PyObject *kwds) {
    PyObject *coefficients, *lower, *upper;
    int exact = 0;
    unsigned long long max_bisections = 160, max_endpoint_bits = 0;
    static char *kwlist[] = {
        "coefficients",      "lower", "upper", "exact", "max_bisections",
        "max_endpoint_bits", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "OOO|pKK", kwlist, &coefficients,
                                     &lower, &upper, &exact, &max_bisections,
                                     &max_endpoint_bits))
        return NULL;
    PyObject *seq = PySequence_Fast(coefficients,
                                    "coefficients must be a nonempty integer sequence");
    if (seq == NULL)
        return NULL;
    Py_ssize_t n = PySequence_Fast_GET_SIZE(seq);
    if (n < 1) {
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError, "coefficient sequence is empty");
        return NULL;
    }
    const char **text = (const char **)PyMem_Calloc((size_t)n, sizeof(char *));
    PyObject **owned = (PyObject **)PyMem_Calloc((size_t)n, sizeof(PyObject *));
    PyObject *objects[8] = {NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL};
    if (text == NULL || owned == NULL) {
        PyMem_Free(text);
        PyMem_Free(owned);
        Py_DECREF(seq);
        return PyErr_NoMemory();
    }
    PyObject **items = PySequence_Fast_ITEMS(seq);
    for (Py_ssize_t i = 0; i < n; ++i) {
        owned[i] = PyObject_Str(items[i]);
        if (owned[i] == NULL)
            goto cleanup;
        text[i] = PyUnicode_AsUTF8(owned[i]);
        if (text[i] == NULL)
            goto cleanup;
    }
    const char *lo_num, *lo_den, *hi_num, *hi_den;
    if (rational_text(lower, &objects[0], &objects[1], &objects[2], &objects[3],
                      &lo_num, &lo_den) != 0 ||
        rational_text(upper, &objects[4], &objects[5], &objects[6], &objects[7],
                      &hi_num, &hi_den) != 0)
        goto cleanup;
    spong_algebraic_sign_policy policy = {(uint64_t)max_bisections,
                                          (uint64_t)max_endpoint_bits};
    spong_algebraic_sign_result result;
    /* Exact GMP work on a const plan, touching no Python object: the plan is
     * read-only for the query, results are allocated per call, and the file
     * has no mutable statics.  Releasing here is what lets the contact scan
     * run its pairs concurrently -- it is ~80% of a portrait. */
    int evaluated;
    Py_BEGIN_ALLOW_THREADS evaluated = spong_sturm_plan_sign_polynomial_at_root(
        self->plan, text, (size_t)n, lo_num, lo_den, hi_num, hi_den, (uint32_t)exact,
        &policy, &result);
    Py_END_ALLOW_THREADS if (evaluated != 0 &&
                             result.status == SPONG_EXACT_INVALID_ARGUMENT) {
        PyErr_SetString(PyExc_ValueError, "invalid isolating interval");
        goto cleanup;
    }
    PyObject *sign = Py_None;
    Py_INCREF(sign);
    if (result.resolved) {
        Py_DECREF(sign);
        sign = PyLong_FromLong((long)result.sign);
        if (sign == NULL)
            goto cleanup;
    }
    for (size_t i = 0; i < 8; ++i)
        Py_XDECREF(objects[i]);
    for (Py_ssize_t i = 0; i < n; ++i)
        Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_DECREF(seq);
    return Py_BuildValue("{s:i,s:N,s:I,s:K,s:K}", "status", (int)result.status, "sign",
                         sign, "resolved", (unsigned int)result.resolved, "bisections",
                         (unsigned long long)result.bisections, "max_endpoint_bits",
                         (unsigned long long)result.max_endpoint_bits);

cleanup:
    for (size_t i = 0; i < 8; ++i)
        Py_XDECREF(objects[i]);
    for (Py_ssize_t i = 0; i < n; ++i)
        Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_DECREF(seq);
    return NULL;
}

static PyObject *NativeSturmPlan_refine(NativeSturmPlan *self, PyObject *args) {
    PyObject *lower, *upper, *relative_width;
    unsigned long long max_bisections = 0, max_endpoint_bits = 0;
    if (!PyArg_ParseTuple(args, "OOO|KK", &lower, &upper, &relative_width,
                          &max_bisections, &max_endpoint_bits))
        return NULL;
    PyObject *objects[12] = {NULL, NULL, NULL, NULL, NULL, NULL,
                             NULL, NULL, NULL, NULL, NULL, NULL};
    const char *lo_num, *lo_den, *hi_num, *hi_den, *rel_num, *rel_den;
    if (rational_text(lower, &objects[0], &objects[1], &objects[2], &objects[3],
                      &lo_num, &lo_den) != 0 ||
        rational_text(upper, &objects[4], &objects[5], &objects[6], &objects[7],
                      &hi_num, &hi_den) != 0 ||
        rational_text(relative_width, &objects[8], &objects[9], &objects[10],
                      &objects[11], &rel_num, &rel_den) != 0)
        goto cleanup;
    spong_refinement_policy policy = {(uint64_t)max_bisections,
                                      (uint64_t)max_endpoint_bits};
    spong_refinement_work work;
    spong_root_interval *interval = NULL;
    int refined;
    Py_BEGIN_ALLOW_THREADS refined =
        spong_sturm_plan_refine(self->plan, lo_num, lo_den, hi_num, hi_den, rel_num,
                                rel_den, &policy, &interval, &work);
    Py_END_ALLOW_THREADS PyObject *item = Py_None;
    Py_INCREF(item);
    if (refined == 0) {
        Py_DECREF(item);
        item =
            Py_BuildValue("ssssI", interval->lower_numerator,
                          interval->lower_denominator, interval->upper_numerator,
                          interval->upper_denominator, (unsigned int)interval->exact);
        if (item == NULL) {
            spong_root_intervals_destroy(interval, 1);
            goto cleanup;
        }
    }
    spong_root_intervals_destroy(interval, refined == 0 ? 1 : 0);
    for (size_t i = 0; i < 12; ++i)
        Py_XDECREF(objects[i]);
    return Py_BuildValue("{s:i,s:N,s:K,s:K}", "status", (int)work.status, "interval",
                         item, "bisections", (unsigned long long)work.bisections,
                         "max_endpoint_bits",
                         (unsigned long long)work.max_endpoint_bits);
cleanup:
    for (size_t i = 0; i < 12; ++i)
        Py_XDECREF(objects[i]);
    return NULL;
}

static PyObject *NativeSturmPlan_stats(NativeSturmPlan *self,
                                       PyObject *Py_UNUSED(ignored)) {
    return Py_BuildValue(
        "{s:i,s:I,s:I,s:i,s:i,s:n,s:K,s:K,s:K,s:K,s:K}", "status",
        (int)self->analysis.status, "distinct_real_roots",
        (unsigned int)self->analysis.distinct_real_roots, "repeated_real_roots",
        (unsigned int)self->analysis.repeated_real_roots, "input_degree",
        (int)self->analysis.input_degree, "squarefree_degree",
        (int)self->analysis.squarefree_degree, "sturm_chain_length",
        (Py_ssize_t)spong_sturm_plan_chain_length(self->plan),
        "sturm_chain_coefficients",
        (unsigned long long)spong_sturm_plan_chain_coefficients(self->plan),
        "prs_steps", (unsigned long long)self->analysis.work.prs_steps,
        "chain_polynomials", (unsigned long long)self->analysis.work.chain_polynomials,
        "chain_coefficients",
        (unsigned long long)self->analysis.work.chain_coefficients,
        "peak_coefficient_bits",
        (unsigned long long)self->analysis.work.peak_coefficient_bits);
}

static PyObject *NativeSturmPlan_isolate(NativeSturmPlan *self, PyObject *args) {
    unsigned long long max_nodes = 0, max_punctures = 0;
    unsigned long long max_endpoint_bits = 0, max_intervals = 0;
    if (!PyArg_ParseTuple(args, "|KKKK", &max_nodes, &max_punctures, &max_endpoint_bits,
                          &max_intervals))
        return NULL;
    spong_isolation_policy policy = {(uint64_t)max_nodes, (uint64_t)max_punctures,
                                     (uint64_t)max_endpoint_bits,
                                     (uint64_t)max_intervals};
    spong_isolation_work work;
    spong_root_interval *intervals = NULL;
    size_t count = 0;
    int isolated;
    Py_BEGIN_ALLOW_THREADS isolated =
        spong_sturm_plan_isolate(self->plan, &policy, &intervals, &count, &work);
    Py_END_ALLOW_THREADS PyObject *items =
        PyList_New(isolated == 0 ? (Py_ssize_t)count : 0);
    if (items == NULL) {
        spong_root_intervals_destroy(intervals, count);
        return NULL;
    }
    for (size_t i = 0; i < count; ++i) {
        PyObject *item = Py_BuildValue(
            "ssssI", intervals[i].lower_numerator, intervals[i].lower_denominator,
            intervals[i].upper_numerator, intervals[i].upper_denominator,
            (unsigned int)intervals[i].exact);
        if (item == NULL) {
            Py_DECREF(items);
            spong_root_intervals_destroy(intervals, count);
            return NULL;
        }
        PyList_SET_ITEM(items, (Py_ssize_t)i, item);
    }
    spong_root_intervals_destroy(intervals, count);
    return Py_BuildValue(
        "{s:i,s:N,s:K,s:K,s:K,s:K,s:K,s:K}", "status", (int)work.status, "intervals",
        items, "subdivision_nodes", (unsigned long long)work.subdivision_nodes,
        "variation_evaluations", (unsigned long long)work.variation_evaluations,
        "polynomial_evaluations", (unsigned long long)work.polynomial_evaluations,
        "puncture_halvings", (unsigned long long)work.puncture_halvings,
        "max_subdivision_depth", (unsigned long long)work.max_subdivision_depth,
        "max_endpoint_bits", (unsigned long long)work.max_endpoint_bits);
}

static int contact_buffer(PyObject *object, Py_buffer *view) {
    if (PyObject_GetBuffer(object, view, PyBUF_FORMAT | PyBUF_ND | PyBUF_STRIDES) < 0)
        return -1;
    if (view->ndim != 2 || view->shape == NULL || view->shape[0] < 2 ||
        view->shape[1] != 2 || view->itemsize != (Py_ssize_t)sizeof(double) ||
        view->format == NULL || strcmp(view->format, "d") != 0 ||
        !PyBuffer_IsContiguous(view, 'C')) {
        PyBuffer_Release(view);
        memset(view, 0, sizeof(*view));
        PyErr_SetString(
            PyExc_ValueError,
            "contact curves must be C-contiguous float64 arrays of shape (n,2)");
        return -1;
    }
    return 0;
}

static void NativeContactScan_dealloc(NativeContactScan *self) {
    spong_contact_scan_destroy(self->scan);
    if (self->second.obj != NULL)
        PyBuffer_Release(&self->second);
    if (self->first.obj != NULL)
        PyBuffer_Release(&self->first);
    Py_TYPE(self)->tp_free((PyObject *)self);
}

static int NativeContactScan_init(NativeContactScan *self, PyObject *args,
                                  PyObject *kwds) {
    PyObject *first, *second;
    double tolerance;
    int self_scan = 0, discharge_monotone = 0;
    static char *kwlist[] = {"first",     "second", "tolerance",
                             "self_scan", "discharge_monotone", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "OOd|pp", kwlist, &first, &second,
                                     &tolerance, &self_scan, &discharge_monotone))
        return -1;
    if (contact_buffer(first, &self->first) < 0)
        return -1;
    if (!self_scan && contact_buffer(second, &self->second) < 0) {
        PyBuffer_Release(&self->first);
        memset(&self->first, 0, sizeof(self->first));
        return -1;
    }
    self->scan = spong_contact_scan_create(
        (const double *)self->first.buf, (size_t)self->first.shape[0],
        self_scan ? NULL : (const double *)self->second.buf,
        self_scan ? 0 : (size_t)self->second.shape[0], tolerance, self_scan);
    if (self->scan == NULL) {
        if (self->second.obj != NULL)
            PyBuffer_Release(&self->second);
        PyBuffer_Release(&self->first);
        memset(&self->first, 0, sizeof(self->first));
        memset(&self->second, 0, sizeof(self->second));
        PyErr_SetString(PyExc_ValueError, "could not initialize contact scan");
        return -1;
    }
    if (discharge_monotone &&
        spong_contact_scan_discharge_monotone(self->scan,
                                              (size_t)self->first.shape[0]) != 0) {
        PyErr_SetString(PyExc_ValueError, "could not prepare monotone discharge");
        return -1;
    }
    return 0;
}

static PyObject *NativeContactScan_iternext(NativeContactScan *self) {
    spong_contact_event event;
    int status = spong_contact_scan_next(self->scan, &event);
    if (status < 0) {
        PyErr_SetString(PyExc_RuntimeError, "native contact scan failed");
        return NULL;
    }
    if (status == 0) {
        PyErr_SetNone(PyExc_StopIteration);
        return NULL;
    }
    const char *kind = event.kind == SPONG_CONTACT_CROSS ? "cross" : "ambiguous";
    return Py_BuildValue("KKs(dd)", (unsigned long long)event.first_segment,
                         (unsigned long long)event.second_segment, kind, event.x,
                         event.y);
}

static PyTypeObject NativeContactScanType = {
    PyVarObject_HEAD_INIT(NULL, 0).tp_name = "spong._native.ContactScan",
    .tp_basicsize = sizeof(NativeContactScan),
    .tp_dealloc = (destructor)NativeContactScan_dealloc,
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Streaming native BVH contact scan over float64 polylines.",
    .tp_iter = PyObject_SelfIter,
    .tp_iternext = (iternextfunc)NativeContactScan_iternext,
    .tp_init = (initproc)NativeContactScan_init,
    .tp_new = PyType_GenericNew,
};

static PyMethodDef NativeSturmPlan_methods[] = {
    {"count", (PyCFunction)NativeSturmPlan_count, METH_VARARGS,
     "Count distinct roots exactly on (lower, upper]."},
    {"sign_at", (PyCFunction)NativeSturmPlan_sign_at, METH_VARARGS,
     "Evaluate the exact sign of the original polynomial."},
    {"sign_polynomial_at_root", (PyCFunction)NativeSturmPlan_sign_polynomial_at_root,
     METH_VARARGS | METH_KEYWORDS,
     "Certify an integer polynomial's sign at an isolated algebraic root."},
    {"refine", (PyCFunction)NativeSturmPlan_refine, METH_VARARGS,
     "Refine a certified one-root interval with bounded exact work."},
    {"isolate", (PyCFunction)NativeSturmPlan_isolate, METH_VARARGS,
     "Isolate all distinct real roots exactly with bounded work."},
    {"stats", (PyCFunction)NativeSturmPlan_stats, METH_NOARGS,
     "Return exact-plan construction statistics."},
    {NULL, NULL, 0, NULL}};

static PyTypeObject NativeSturmPlanType = {
    PyVarObject_HEAD_INIT(NULL, 0).tp_name = "spong._native.SturmPlan",
    .tp_basicsize = sizeof(NativeSturmPlan),
    .tp_dealloc = (destructor)NativeSturmPlan_dealloc,
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Persistent exact GMP squarefree Sturm chain.",
    .tp_methods = NativeSturmPlan_methods,
    .tp_init = (initproc)NativeSturmPlan_init,
    .tp_new = PyType_GenericNew,
};

/* Decimal strings for a sequence of Python ints: text[i] stays valid while
 * owned[i] does.  Returns the count, or -1 with an exception set. */
static Py_ssize_t decimal_strings(PyObject *seq, const char ***text, PyObject ***owned) {
    Py_ssize_t n = PySequence_Fast_GET_SIZE(seq);
    *text = (const char **)PyMem_Calloc((size_t)(n ? n : 1), sizeof(char *));
    *owned = (PyObject **)PyMem_Calloc((size_t)(n ? n : 1), sizeof(PyObject *));
    if (*text == NULL || *owned == NULL) {
        PyErr_NoMemory();
        return -1;
    }
    PyObject **items = PySequence_Fast_ITEMS(seq);
    for (Py_ssize_t i = 0; i < n; ++i) {
        (*owned)[i] = PyObject_Str(items[i]);
        if ((*owned)[i] == NULL)
            return -1;
        (*text)[i] = PyUnicode_AsUTF8((*owned)[i]);
        if ((*text)[i] == NULL)
            return -1;
    }
    return n;
}

static void decimal_strings_free(PyObject *seq, const char **text, PyObject **owned) {
    if (seq != NULL && owned != NULL)
        for (Py_ssize_t i = 0; i < PySequence_Fast_GET_SIZE(seq); ++i)
            Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_XDECREF(seq);
}

static PyObject *native_polynomial_gcd(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *p_obj, *q_obj, *result = NULL;
    if (!PyArg_ParseTuple(args, "OO", &p_obj, &q_obj))
        return NULL;
    PyObject *p = PySequence_Fast(p_obj, "p must be a sequence");
    PyObject *q = p == NULL ? NULL : PySequence_Fast(q_obj, "q must be a sequence");
    const char **pt = NULL, **qt = NULL;
    PyObject **po = NULL, **qo = NULL;
    if (q != NULL) {
        Py_ssize_t np = decimal_strings(p, &pt, &po);
        Py_ssize_t nq = np < 0 ? -1 : decimal_strings(q, &qt, &qo);
        if (nq >= 0) {
            spong_exact_policy policy = {0, 0, 0};
            char **g = NULL;
            size_t count = 0;
            int status;
            Py_BEGIN_ALLOW_THREADS status = spong_polynomial_gcd_decimal(
                pt, (size_t)np, qt, (size_t)nq, &policy, &g, &count);
            Py_END_ALLOW_THREADS
            if (status != SPONG_EXACT_OK) {
                PyErr_Format(PyExc_ArithmeticError,
                             "native polynomial gcd refused with status %d", status);
            } else {
                result = PyTuple_New((Py_ssize_t)count);
                for (size_t i = 0; result != NULL && i < count; ++i) {
                    PyObject *v = PyLong_FromString(g[i], NULL, 10);
                    if (v == NULL)
                        Py_CLEAR(result);
                    else
                        PyTuple_SET_ITEM(result, (Py_ssize_t)i, v);
                }
                spong_polynomial_gcd_free(g, count);
            }
        }
    }
    decimal_strings_free(q, qt, qo);
    decimal_strings_free(p, pt, po);
    return result;
}

static PyObject *native_poincare_pullback(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *coefficients, *selected;
    Py_ssize_t nu, ns;
    const char *lambda_u, *lambda_s;
    unsigned long long precision_bits = 192;
    if (!PyArg_ParseTuple(args, "OnnOss|K", &coefficients, &nu, &ns, &selected,
                          &lambda_u, &lambda_s, &precision_bits))
        return NULL;
    if (nu < 1 || ns < 1 || nu > PY_SSIZE_T_MAX / ns || nu * ns > PY_SSIZE_T_MAX / 2) {
        PyErr_SetString(PyExc_ValueError, "invalid normal polynomial shape");
        return NULL;
    }
    PyObject *seq =
        PySequence_Fast(coefficients, "normal coefficients must be a flat sequence");
    if (seq == NULL)
        return NULL;
    Py_ssize_t count = PySequence_Fast_GET_SIZE(seq);
    if (count != 2 * nu * ns) {
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError, "normal coefficient count mismatch");
        return NULL;
    }
    const char **text = (const char **)PyMem_Calloc((size_t)count, sizeof(char *));
    PyObject **owned = (PyObject **)PyMem_Calloc((size_t)count, sizeof(PyObject *));
    if (text == NULL || owned == NULL) {
        PyMem_Free(text);
        PyMem_Free(owned);
        Py_DECREF(seq);
        return PyErr_NoMemory();
    }
    PyObject **items = PySequence_Fast_ITEMS(seq);
    for (Py_ssize_t i = 0; i < count; ++i) {
        owned[i] = PyObject_Str(items[i]);
        if (owned[i] == NULL)
            goto cleanup;
        text[i] = PyUnicode_AsUTF8(owned[i]);
        if (text[i] == NULL)
            goto cleanup;
    }
    double *map = NULL;
    Py_ssize_t map_count = 0;
    if (copy_seq(selected, &map, &map_count) != 0)
        goto cleanup;
    if (map_count != 6) {
        PyMem_Free(map);
        PyErr_SetString(PyExc_ValueError, "selected map must have 6 entries");
        goto cleanup;
    }
    spong_vector_polynomial result;
    /* The strings stay alive through owned[] and args; the GMP work touches no
     * Python object. */
    int status;
    Py_BEGIN_ALLOW_THREADS status =
        spong_poincare_pullback_decimal(text, (size_t)nu, (size_t)ns, map, lambda_u,
                                        lambda_s, (uint64_t)precision_bits, &result);
    Py_END_ALLOW_THREADS
    PyMem_Free(map);
    if (status != SPONG_EXACT_OK) {
        PyErr_Format(PyExc_ArithmeticError,
                     "native Poincare pullback refused with status %d", status);
        goto cleanup;
    }
    PyObject *components = PyTuple_New(2);
    if (components == NULL) {
        spong_vector_polynomial_destroy(&result);
        goto cleanup;
    }
    for (size_t component = 0; component < 2; ++component) {
        PyObject *rows = PyTuple_New((Py_ssize_t)result.u_count);
        if (rows == NULL) {
            Py_DECREF(components);
            spong_vector_polynomial_destroy(&result);
            goto cleanup;
        }
        PyTuple_SET_ITEM(components, (Py_ssize_t)component, rows);
        for (size_t i = 0; i < result.u_count; ++i) {
            PyObject *row = PyTuple_New((Py_ssize_t)result.s_count);
            if (row == NULL) {
                Py_DECREF(components);
                spong_vector_polynomial_destroy(&result);
                goto cleanup;
            }
            PyTuple_SET_ITEM(rows, (Py_ssize_t)i, row);
            for (size_t j = 0; j < result.s_count; ++j) {
                PyObject *value = PyFloat_FromDouble(
                    result.coefficients[(component * result.u_count + i) *
                                            result.s_count +
                                        j]);
                if (value == NULL) {
                    Py_DECREF(components);
                    spong_vector_polynomial_destroy(&result);
                    goto cleanup;
                }
                PyTuple_SET_ITEM(row, (Py_ssize_t)j, value);
            }
        }
    }
    spong_vector_polynomial_destroy(&result);
    for (Py_ssize_t i = 0; i < count; ++i)
        Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_DECREF(seq);
    return components;

cleanup:
    for (Py_ssize_t i = 0; i < count; ++i)
        Py_XDECREF(owned[i]);
    PyMem_Free(text);
    PyMem_Free(owned);
    Py_DECREF(seq);
    return NULL;
}

typedef struct {
    PyObject *numerator;
    PyObject *denominator;
    spong_rational_input input;
} RationalText;

static void rational_text_clear(RationalText *value) {
    Py_XDECREF(value->numerator);
    Py_XDECREF(value->denominator);
    memset(value, 0, sizeof(*value));
}

static int rational_text_from_object(PyObject *object, RationalText *out) {
    memset(out, 0, sizeof(*out));
    PyObject *numerator = PyObject_GetAttrString(object, "numerator");
    PyObject *denominator = PyObject_GetAttrString(object, "denominator");
    if (numerator == NULL || denominator == NULL) {
        Py_XDECREF(numerator);
        Py_XDECREF(denominator);
        PyErr_SetString(PyExc_TypeError,
                        "exact values must expose numerator/denominator");
        return -1;
    }
    out->numerator = PyObject_Str(numerator);
    out->denominator = PyObject_Str(denominator);
    Py_DECREF(numerator);
    Py_DECREF(denominator);
    if (out->numerator == NULL || out->denominator == NULL) {
        rational_text_clear(out);
        return -1;
    }
    out->input.numerator = PyUnicode_AsUTF8(out->numerator);
    out->input.denominator = PyUnicode_AsUTF8(out->denominator);
    if (out->input.numerator == NULL || out->input.denominator == NULL) {
        rational_text_clear(out);
        return -1;
    }
    return 0;
}

typedef struct {
    PyObject *sequence;
    RationalText *text;
    spong_rational_input *input;
    Py_ssize_t count;
} RationalSequence;

static void rational_sequence_clear(RationalSequence *sequence) {
    if (sequence->text != NULL) {
        for (Py_ssize_t i = 0; i < sequence->count; ++i)
            rational_text_clear(&sequence->text[i]);
    }
    PyMem_Free(sequence->text);
    PyMem_Free(sequence->input);
    Py_XDECREF(sequence->sequence);
    memset(sequence, 0, sizeof(*sequence));
}

static int rational_sequence_from_object(PyObject *object, RationalSequence *out,
                                         const char *message) {
    memset(out, 0, sizeof(*out));
    out->sequence = PySequence_Fast(object, message);
    if (out->sequence == NULL)
        return -1;
    out->count = PySequence_Fast_GET_SIZE(out->sequence);
    if (out->count < 1) {
        PyErr_SetString(PyExc_ValueError, "exact coefficient array is empty");
        rational_sequence_clear(out);
        return -1;
    }
    out->text = (RationalText *)PyMem_Calloc((size_t)out->count, sizeof(RationalText));
    out->input = (spong_rational_input *)PyMem_Calloc((size_t)out->count,
                                                      sizeof(spong_rational_input));
    if (out->text == NULL || out->input == NULL) {
        PyErr_NoMemory();
        rational_sequence_clear(out);
        return -1;
    }
    PyObject **items = PySequence_Fast_ITEMS(out->sequence);
    for (Py_ssize_t i = 0; i < out->count; ++i) {
        if (rational_text_from_object(items[i], &out->text[i]) != 0) {
            rational_sequence_clear(out);
            return -1;
        }
        out->input[i] = out->text[i].input;
    }
    return 0;
}

static PyObject *native_level_normal_reference(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *a, *b, *curve, *result = NULL;
    int direction;
    RationalSequence alpha = {0}, beta = {0};
    Py_buffer view = {0};
    spong_level_normal_measurement *rows = NULL;
    if (!PyArg_ParseTuple(args, "OOOi", &a, &b, &curve, &direction)) return NULL;
    if (rational_sequence_from_object(a, &alpha, "alpha must be nonempty")
            || rational_sequence_from_object(b, &beta, "beta must be nonempty")
            || contact_buffer(curve, &view)) goto done;
    Py_ssize_t count = view.shape[0]-1;
    rows = PyMem_Calloc((size_t)count, sizeof(*rows));
    if (rows == NULL) { PyErr_NoMemory(); goto done; }
    int rc;
    Py_BEGIN_ALLOW_THREADS
    rc = spong_level_normal_reference(alpha.input, (size_t)alpha.count,
        beta.input, (size_t)beta.count, view.buf, (size_t)view.shape[0], direction, rows);
    Py_END_ALLOW_THREADS
    if (rc != 0) {
        PyErr_SetString(PyExc_ValueError, "invalid level-normal reference input");
        goto done;
    }
    result = PyList_New(count);
    if (result == NULL) goto done;
    for (Py_ssize_t i = 0; i < count; ++i) {
        PyObject *row = Py_BuildValue("idiii", rows[i].status, rows[i].sin_squared,
            rows[i].cross_nonzero, rows[i].flow_alignment, rows[i].loss_direction);
        if (row == NULL) { Py_CLEAR(result); goto done; }
        PyList_SET_ITEM(result, i, row);
    }
done:
    PyMem_Free(rows);
    if (view.obj != NULL) PyBuffer_Release(&view);
    rational_sequence_clear(&alpha); rational_sequence_clear(&beta);
    return result;
}

static PyObject *owned_rational_tuple(const spong_owned_rational *value) {
    if (value->numerator == NULL || value->denominator == NULL) {
        Py_RETURN_NONE;
    }
    /* Python deliberately caps decimal-to-int conversions at roughly 4300
     * digits.  Exact tube endpoints can legitimately exceed that while still
     * fitting the backend's rational-bit budget.  Validate with GMP, export
     * in base 16 (a power-of-two base has no CPython digit cap), and only then
     * construct the frontend integer. */
    mpz_t parsed;
    mpz_init(parsed);
    if (mpz_set_str(parsed, value->numerator, 10) != 0) {
        mpz_clear(parsed);
        PyErr_SetString(PyExc_RuntimeError,
                        "native certificate returned a bad numerator");
        return NULL;
    }
    size_t digits = mpz_sizeinbase(parsed, 16) + 3;
    char *hex = (char *)PyMem_Malloc(digits);
    if (hex == NULL) {
        mpz_clear(parsed);
        return PyErr_NoMemory();
    }
    mpz_get_str(hex, 16, parsed);
    char *end = NULL;
    PyObject *numerator = PyLong_FromString(hex, &end, 16);
    int numerator_complete = end != NULL && *end == '\0';
    PyMem_Free(hex);
    if (numerator == NULL || !numerator_complete) {
        Py_XDECREF(numerator);
        mpz_clear(parsed);
        PyErr_SetString(PyExc_RuntimeError,
                        "native certificate returned a bad numerator");
        return NULL;
    }
    if (mpz_set_str(parsed, value->denominator, 10) != 0) {
        Py_DECREF(numerator);
        mpz_clear(parsed);
        PyErr_SetString(PyExc_RuntimeError,
                        "native certificate returned a bad denominator");
        return NULL;
    }
    digits = mpz_sizeinbase(parsed, 16) + 3;
    hex = (char *)PyMem_Malloc(digits);
    if (hex == NULL) {
        Py_DECREF(numerator);
        mpz_clear(parsed);
        return PyErr_NoMemory();
    }
    mpz_get_str(hex, 16, parsed);
    end = NULL;
    PyObject *denominator = PyLong_FromString(hex, &end, 16);
    int denominator_complete = end != NULL && *end == '\0';
    PyMem_Free(hex);
    mpz_clear(parsed);
    if (denominator == NULL || !denominator_complete) {
        Py_DECREF(numerator);
        Py_XDECREF(denominator);
        PyErr_SetString(PyExc_RuntimeError,
                        "native certificate returned a bad denominator");
        return NULL;
    }
    return Py_BuildValue("NN", numerator, denominator);
}

static PyObject *owned_interval_tuple(const spong_owned_rational_interval *value) {
    if (value->lower.numerator == NULL || value->upper.numerator == NULL)
        Py_RETURN_NONE;
    PyObject *lower = owned_rational_tuple(&value->lower);
    PyObject *upper = owned_rational_tuple(&value->upper);
    if (lower == NULL || upper == NULL) {
        Py_XDECREF(lower);
        Py_XDECREF(upper);
        return NULL;
    }
    return Py_BuildValue("NN", lower, upper);
}

static PyObject *native_b_parameter_handoff(PyObject *self, PyObject *args,
                                            PyObject *kwds) {
    (void)self;
    PyObject *alpha_obj, *beta_obj, *n_obj, *constant_obj;
    PyObject *centres_obj, *initial_obj, *target_obj;
    PyObject *max_radius_obj = Py_None;
    unsigned long long max_inflations = 32;
    unsigned long long max_slab_bisections = 10;
    unsigned long long max_projection_bisections = 24;
    unsigned long long max_projection_subboxes = 4096;
    unsigned long long max_rational_bits = 16384;
    unsigned long long radius_round_bits = 192;
    int verify_n_identity = 1;
    static char *kwlist[] = {"alpha",
                             "beta",
                             "n",
                             "loss_constant",
                             "centres",
                             "initial_y_interval",
                             "target_level",
                             "max_radius",
                             "max_inflations",
                             "max_slab_bisections",
                             "max_projection_bisections",
                             "max_projection_subboxes",
                             "max_rational_bits",
                             "radius_round_bits",
                             "verify_n_identity",
                             NULL};
    if (!PyArg_ParseTupleAndKeywords(
            args, kwds, "OOOOOOO|OKKKKKKp", kwlist, &alpha_obj, &beta_obj, &n_obj,
            &constant_obj, &centres_obj, &initial_obj, &target_obj, &max_radius_obj,
            &max_inflations, &max_slab_bisections, &max_projection_bisections,
            &max_projection_subboxes, &max_rational_bits, &radius_round_bits,
            &verify_n_identity))
        return NULL;

    RationalSequence alpha = {0}, beta = {0}, n = {0};
    RationalText constant = {0}, target = {0}, max_radius = {0};
    RationalText initial[2] = {{0}, {0}};
    PyObject *initial_seq = NULL, *centre_seq = NULL;
    RationalText *centre_text = NULL;
    spong_b_parameter_centre *centres = NULL;
    PyObject **centre_rows = NULL;
    Py_ssize_t centre_count = 0;
    spong_b_parameter_result result;
    memset(&result, 0, sizeof(result));

    if (rational_sequence_from_object(alpha_obj, &alpha,
                                      "alpha must be a nonempty sequence") != 0 ||
        rational_sequence_from_object(beta_obj, &beta,
                                      "beta must be a nonempty sequence") != 0 ||
        rational_sequence_from_object(n_obj, &n, "n must be a nonempty sequence") !=
            0 ||
        rational_text_from_object(constant_obj, &constant) != 0 ||
        rational_text_from_object(target_obj, &target) != 0)
        goto cleanup;
    if (max_radius_obj != Py_None &&
        rational_text_from_object(max_radius_obj, &max_radius) != 0)
        goto cleanup;
    initial_seq =
        PySequence_Fast(initial_obj, "initial_y_interval must contain lower and upper");
    if (initial_seq == NULL)
        goto cleanup;
    if (PySequence_Fast_GET_SIZE(initial_seq) != 2) {
        PyErr_SetString(PyExc_ValueError, "initial_y_interval must have length two");
        goto cleanup;
    }
    for (int i = 0; i < 2; ++i)
        if (rational_text_from_object(PySequence_Fast_ITEMS(initial_seq)[i],
                                      &initial[i]) != 0)
            goto cleanup;

    centre_seq =
        PySequence_Fast(centres_obj, "centres must be a sequence of (level,b,y)");
    if (centre_seq == NULL)
        goto cleanup;
    centre_count = PySequence_Fast_GET_SIZE(centre_seq);
    if (centre_count < 2) {
        PyErr_SetString(PyExc_ValueError, "at least two centres are required");
        goto cleanup;
    }
    centre_text =
        (RationalText *)PyMem_Calloc((size_t)centre_count * 3, sizeof(RationalText));
    centres = (spong_b_parameter_centre *)PyMem_Calloc(
        (size_t)centre_count, sizeof(spong_b_parameter_centre));
    centre_rows = (PyObject **)PyMem_Calloc((size_t)centre_count, sizeof(PyObject *));
    if (centre_text == NULL || centres == NULL || centre_rows == NULL) {
        PyErr_NoMemory();
        goto cleanup;
    }
    for (Py_ssize_t i = 0; i < centre_count; ++i) {
        centre_rows[i] = PySequence_Fast(PySequence_Fast_ITEMS(centre_seq)[i],
                                         "each centre must be a (level,b,y) triple");
        if (centre_rows[i] == NULL)
            goto cleanup;
        if (PySequence_Fast_GET_SIZE(centre_rows[i]) != 3) {
            PyErr_SetString(PyExc_ValueError, "each centre must have length three");
            goto cleanup;
        }
        PyObject **items = PySequence_Fast_ITEMS(centre_rows[i]);
        for (int j = 0; j < 3; ++j)
            if (rational_text_from_object(items[j], &centre_text[3 * i + j]) != 0)
                goto cleanup;
        centres[i].level = centre_text[3 * i].input;
        centres[i].b = centre_text[3 * i + 1].input;
        centres[i].y = centre_text[3 * i + 2].input;
    }

    spong_exact_loss_pencil pencil = {
        alpha.input, (size_t)alpha.count, beta.input,    (size_t)beta.count,
        n.input,     (size_t)n.count,     constant.input};
    spong_b_parameter_policy policy = {(uint64_t)max_inflations,
                                       (uint64_t)max_slab_bisections,
                                       (uint64_t)max_projection_bisections,
                                       (uint64_t)max_projection_subboxes,
                                       (uint64_t)max_rational_bits,
                                       (uint64_t)radius_round_bits,
                                       (uint32_t)verify_n_identity};
    Py_BEGIN_ALLOW_THREADS(void) spong_b_parameter_handoff_decimal(
        &pencil, centres, (size_t)centre_count, &initial[0].input, &initial[1].input,
        &target.input, max_radius_obj == Py_None ? NULL : &max_radius.input, &policy,
        &result);
    Py_END_ALLOW_THREADS

        PyObject *target_b = owned_interval_tuple(&result.target_b);
    PyObject *target_y = owned_interval_tuple(&result.target_y);
    PyObject *minimum_face = owned_rational_tuple(&result.minimum_face_margin);
    PyObject *minimum_norm =
        owned_rational_tuple(&result.minimum_gradient_norm_squared);
    if (target_b == NULL || target_y == NULL || minimum_face == NULL ||
        minimum_norm == NULL) {
        Py_XDECREF(target_b);
        Py_XDECREF(target_y);
        Py_XDECREF(minimum_face);
        Py_XDECREF(minimum_norm);
        goto cleanup;
    }
    PyObject *output = Py_BuildValue(
        "{s:i,s:s,s:i,s:s,s:i,s:I,s:I,s:N,s:N,s:N,s:N,"
        "s:{s:K,s:K,s:K,s:K,s:K,s:K,s:K,s:K}}",
        "status", (int)result.status, "status_name",
        spong_smale_status_name(result.status), "primary_reason",
        (int)result.primary_reason, "reason_name",
        spong_smale_reason_name(result.primary_reason), "b_direction",
        (int)result.b_direction, "tube_validated", (unsigned int)result.tube_validated,
        "projection_validated", (unsigned int)result.projection_validated, "target_b",
        target_b, "target_y", target_y, "minimum_face_margin", minimum_face,
        "minimum_gradient_norm_squared", minimum_norm, "work", "input_rationals",
        (unsigned long long)result.work.input_rationals, "slabs_accepted",
        (unsigned long long)result.work.slabs_accepted, "slab_bisections",
        (unsigned long long)result.work.slab_bisections, "inflation_steps",
        (unsigned long long)result.work.inflation_steps, "interval_evaluations",
        (unsigned long long)result.work.interval_evaluations, "projection_subboxes",
        (unsigned long long)result.work.projection_subboxes, "projection_depth",
        (unsigned long long)result.work.projection_depth, "peak_rational_bits",
        (unsigned long long)result.work.peak_rational_bits);
    spong_b_parameter_result_destroy(&result);
    result.status = SPONG_SMALE_INTERNAL_FAILURE;

    for (Py_ssize_t i = 0; i < centre_count * 3; ++i)
        rational_text_clear(&centre_text[i]);
    for (Py_ssize_t i = 0; i < centre_count; ++i)
        Py_XDECREF(centre_rows[i]);
    PyMem_Free(centre_text);
    PyMem_Free(centres);
    PyMem_Free(centre_rows);
    Py_DECREF(centre_seq);
    Py_DECREF(initial_seq);
    for (int i = 0; i < 2; ++i)
        rational_text_clear(&initial[i]);
    rational_text_clear(&constant);
    rational_text_clear(&target);
    rational_text_clear(&max_radius);
    rational_sequence_clear(&alpha);
    rational_sequence_clear(&beta);
    rational_sequence_clear(&n);
    return output;

cleanup:
    spong_b_parameter_result_destroy(&result);
    if (centre_text != NULL)
        for (Py_ssize_t i = 0; i < centre_count * 3; ++i)
            rational_text_clear(&centre_text[i]);
    if (centre_rows != NULL)
        for (Py_ssize_t i = 0; i < centre_count; ++i)
            Py_XDECREF(centre_rows[i]);
    PyMem_Free(centre_text);
    PyMem_Free(centres);
    PyMem_Free(centre_rows);
    Py_XDECREF(centre_seq);
    Py_XDECREF(initial_seq);
    for (int i = 0; i < 2; ++i)
        rational_text_clear(&initial[i]);
    rational_text_clear(&constant);
    rational_text_clear(&target);
    rational_text_clear(&max_radius);
    rational_sequence_clear(&alpha);
    rational_sequence_clear(&beta);
    rational_sequence_clear(&n);
    return NULL;
}

static PyObject *native_sheet_flow_tube(PyObject *self, PyObject *args,
                                        PyObject *kwds) {
    (void)self;
    PyObject *alpha_obj, *beta_obj, *n_obj, *constant_obj;
    PyObject *centres_obj, *initial_b_obj, *initial_y_obj;
    PyObject *max_radius_obj = Py_None;
    int sheet;
    unsigned long long max_inflations = 32;
    unsigned long long max_slab_bisections = 10;
    unsigned long long max_projection_bisections = 24;
    unsigned long long max_projection_subboxes = 4096;
    unsigned long long max_rational_bits = 16384;
    unsigned long long radius_round_bits = 192;
    unsigned long long sqrt_bits = 192;
    int verify_n_identity = 1;
    static char *kwlist[] = {"alpha",
                             "beta",
                             "n",
                             "loss_constant",
                             "centres",
                             "initial_b_interval",
                             "initial_y_interval",
                             "sheet",
                             "max_radius",
                             "max_inflations",
                             "max_slab_bisections",
                             "max_projection_bisections",
                             "max_projection_subboxes",
                             "max_rational_bits",
                             "radius_round_bits",
                             "sqrt_bits",
                             "verify_n_identity",
                             NULL};
    if (!PyArg_ParseTupleAndKeywords(
            args, kwds, "OOOOOOOi|OKKKKKKKp", kwlist, &alpha_obj, &beta_obj, &n_obj,
            &constant_obj, &centres_obj, &initial_b_obj, &initial_y_obj, &sheet,
            &max_radius_obj, &max_inflations, &max_slab_bisections,
            &max_projection_bisections, &max_projection_subboxes, &max_rational_bits,
            &radius_round_bits, &sqrt_bits, &verify_n_identity))
        return NULL;

    RationalSequence alpha = {0}, beta = {0}, n = {0};
    RationalText constant = {0}, max_radius = {0};
    RationalText initial_b[2] = {{0}, {0}};
    RationalText initial_y[2] = {{0}, {0}};
    PyObject *initial_b_seq = NULL, *initial_y_seq = NULL, *centre_seq = NULL;
    RationalText *centre_text = NULL;
    spong_b_parameter_centre *centres = NULL;
    PyObject **centre_rows = NULL;
    Py_ssize_t centre_count = 0;
    spong_sheet_tube_result result;
    memset(&result, 0, sizeof(result));

    if (rational_sequence_from_object(alpha_obj, &alpha,
                                      "alpha must be a nonempty sequence") != 0 ||
        rational_sequence_from_object(beta_obj, &beta,
                                      "beta must be a nonempty sequence") != 0 ||
        rational_sequence_from_object(n_obj, &n, "n must be a nonempty sequence") !=
            0 ||
        rational_text_from_object(constant_obj, &constant) != 0)
        goto cleanup;
    if (max_radius_obj != Py_None &&
        rational_text_from_object(max_radius_obj, &max_radius) != 0)
        goto cleanup;
    initial_b_seq = PySequence_Fast(initial_b_obj,
                                    "initial_b_interval must contain lower and upper");
    initial_y_seq = PySequence_Fast(initial_y_obj,
                                    "initial_y_interval must contain lower and upper");
    if (initial_b_seq == NULL || initial_y_seq == NULL)
        goto cleanup;
    if (PySequence_Fast_GET_SIZE(initial_b_seq) != 2 ||
        PySequence_Fast_GET_SIZE(initial_y_seq) != 2) {
        PyErr_SetString(PyExc_ValueError,
                        "initial intervals must each have length two");
        goto cleanup;
    }
    for (int i = 0; i < 2; ++i) {
        if (rational_text_from_object(PySequence_Fast_ITEMS(initial_b_seq)[i],
                                      &initial_b[i]) != 0 ||
            rational_text_from_object(PySequence_Fast_ITEMS(initial_y_seq)[i],
                                      &initial_y[i]) != 0)
            goto cleanup;
    }

    centre_seq =
        PySequence_Fast(centres_obj, "centres must be a sequence of (level,b,y)");
    if (centre_seq == NULL)
        goto cleanup;
    centre_count = PySequence_Fast_GET_SIZE(centre_seq);
    if (centre_count < 2) {
        PyErr_SetString(PyExc_ValueError, "at least two centres are required");
        goto cleanup;
    }
    centre_text =
        (RationalText *)PyMem_Calloc((size_t)centre_count * 3, sizeof(RationalText));
    centres = (spong_b_parameter_centre *)PyMem_Calloc(
        (size_t)centre_count, sizeof(spong_b_parameter_centre));
    centre_rows = (PyObject **)PyMem_Calloc((size_t)centre_count, sizeof(PyObject *));
    if (centre_text == NULL || centres == NULL || centre_rows == NULL) {
        PyErr_NoMemory();
        goto cleanup;
    }
    for (Py_ssize_t i = 0; i < centre_count; ++i) {
        centre_rows[i] = PySequence_Fast(PySequence_Fast_ITEMS(centre_seq)[i],
                                         "each centre must be a (level,b,y) triple");
        if (centre_rows[i] == NULL)
            goto cleanup;
        if (PySequence_Fast_GET_SIZE(centre_rows[i]) != 3) {
            PyErr_SetString(PyExc_ValueError, "each centre must have length three");
            goto cleanup;
        }
        PyObject **items = PySequence_Fast_ITEMS(centre_rows[i]);
        for (int j = 0; j < 3; ++j)
            if (rational_text_from_object(items[j], &centre_text[3 * i + j]) != 0)
                goto cleanup;
        centres[i].level = centre_text[3 * i].input;
        centres[i].b = centre_text[3 * i + 1].input;
        centres[i].y = centre_text[3 * i + 2].input;
    }

    spong_exact_loss_pencil pencil = {
        alpha.input, (size_t)alpha.count, beta.input,    (size_t)beta.count,
        n.input,     (size_t)n.count,     constant.input};
    spong_sheet_tube_policy policy = {(uint64_t)max_inflations,
                                      (uint64_t)max_slab_bisections,
                                      (uint64_t)max_projection_bisections,
                                      (uint64_t)max_projection_subboxes,
                                      (uint64_t)max_rational_bits,
                                      (uint64_t)radius_round_bits,
                                      (uint64_t)sqrt_bits,
                                      (uint32_t)verify_n_identity};
    Py_BEGIN_ALLOW_THREADS(void) spong_sheet_flow_tube_decimal(
        &pencil, centres, (size_t)centre_count, &initial_b[0].input,
        &initial_b[1].input, &initial_y[0].input, &initial_y[1].input, (int32_t)sheet,
        max_radius_obj == Py_None ? NULL : &max_radius.input, &policy, &result);
    Py_END_ALLOW_THREADS

        PyObject *terminal_b = owned_interval_tuple(&result.terminal_b);
    PyObject *terminal_y = owned_interval_tuple(&result.terminal_y);
    PyObject *minimum_face = owned_rational_tuple(&result.minimum_face_margin);
    PyObject *minimum_norm =
        owned_rational_tuple(&result.minimum_gradient_norm_squared);
    if (terminal_b == NULL || terminal_y == NULL || minimum_face == NULL ||
        minimum_norm == NULL) {
        Py_XDECREF(terminal_b);
        Py_XDECREF(terminal_y);
        Py_XDECREF(minimum_face);
        Py_XDECREF(minimum_norm);
        goto cleanup;
    }
    PyObject *output = Py_BuildValue(
        "{s:i,s:s,s:i,s:s,s:i,s:i,s:I,s:I,s:N,s:N,s:N,s:N,"
        "s:{s:K,s:K,s:K,s:K,s:K,s:K,s:K,s:K}}",
        "status", (int)result.status, "status_name",
        spong_smale_status_name(result.status), "primary_reason",
        (int)result.primary_reason, "reason_name",
        spong_smale_reason_name(result.primary_reason), "level_direction",
        (int)result.level_direction, "sheet", (int)result.sheet, "tube_validated",
        (unsigned int)result.tube_validated, "projection_validated",
        (unsigned int)result.projection_validated, "terminal_b", terminal_b,
        "terminal_y", terminal_y, "minimum_face_margin", minimum_face,
        "minimum_gradient_norm_squared", minimum_norm, "work", "input_rationals",
        (unsigned long long)result.work.input_rationals, "slabs_accepted",
        (unsigned long long)result.work.slabs_accepted, "slab_bisections",
        (unsigned long long)result.work.slab_bisections, "inflation_steps",
        (unsigned long long)result.work.inflation_steps, "interval_evaluations",
        (unsigned long long)result.work.interval_evaluations, "projection_subboxes",
        (unsigned long long)result.work.projection_subboxes, "projection_depth",
        (unsigned long long)result.work.projection_depth, "peak_rational_bits",
        (unsigned long long)result.work.peak_rational_bits);
    spong_sheet_tube_result_destroy(&result);
    result.status = SPONG_SMALE_INTERNAL_FAILURE;

    for (Py_ssize_t i = 0; i < centre_count * 3; ++i)
        rational_text_clear(&centre_text[i]);
    for (Py_ssize_t i = 0; i < centre_count; ++i)
        Py_XDECREF(centre_rows[i]);
    PyMem_Free(centre_text);
    PyMem_Free(centres);
    PyMem_Free(centre_rows);
    Py_DECREF(centre_seq);
    Py_DECREF(initial_b_seq);
    Py_DECREF(initial_y_seq);
    for (int i = 0; i < 2; ++i) {
        rational_text_clear(&initial_b[i]);
        rational_text_clear(&initial_y[i]);
    }
    rational_text_clear(&constant);
    rational_text_clear(&max_radius);
    rational_sequence_clear(&alpha);
    rational_sequence_clear(&beta);
    rational_sequence_clear(&n);
    return output;

cleanup:
    spong_sheet_tube_result_destroy(&result);
    if (centre_text != NULL)
        for (Py_ssize_t i = 0; i < centre_count * 3; ++i)
            rational_text_clear(&centre_text[i]);
    if (centre_rows != NULL)
        for (Py_ssize_t i = 0; i < centre_count; ++i)
            Py_XDECREF(centre_rows[i]);
    PyMem_Free(centre_text);
    PyMem_Free(centres);
    PyMem_Free(centre_rows);
    Py_XDECREF(centre_seq);
    Py_XDECREF(initial_b_seq);
    Py_XDECREF(initial_y_seq);
    for (int i = 0; i < 2; ++i) {
        rational_text_clear(&initial_b[i]);
        rational_text_clear(&initial_y[i]);
    }
    rational_text_clear(&constant);
    rational_text_clear(&max_radius);
    rational_sequence_clear(&alpha);
    rational_sequence_clear(&beta);
    rational_sequence_clear(&n);
    return NULL;
}

static PyObject *native_local_launch(PyObject *self, PyObject *args, PyObject *kwds) {
    (void)self;
    PyObject *alpha_obj, *beta_obj, *n_obj, *constant_obj;
    PyObject *critical_obj, *frame_obj, *map_obj, *ld_obj, *reach_obj;
    const char *source;
    int orientation;
    unsigned long long max_reach_halvings = 24, max_slope_doublings = 96;
    unsigned long long tangent_bisections = 80, section_bisections = 40;
    unsigned long long frobenius_subdivisions = 8, max_rational_bits = 16384;
    int verify_n_identity = 1, require_frobenius = 1;
    static char *kwlist[] = {"alpha",
                             "beta",
                             "n",
                             "loss_constant",
                             "critical_source",
                             "critical_b_interval",
                             "frame",
                             "selected_map",
                             "departing_eigenvalue",
                             "desired_reach",
                             "orientation",
                             "max_reach_halvings",
                             "max_slope_doublings",
                             "tangent_bisections",
                             "section_bisections",
                             "frobenius_subdivisions",
                             "max_rational_bits",
                             "verify_n_identity",
                             "require_frobenius",
                             NULL};
    if (!PyArg_ParseTupleAndKeywords(
            args, kwds, "OOOOsOOOOOi|KKKKKKpp", kwlist, &alpha_obj, &beta_obj, &n_obj,
            &constant_obj, &source, &critical_obj, &frame_obj, &map_obj, &ld_obj,
            &reach_obj, &orientation, &max_reach_halvings, &max_slope_doublings,
            &tangent_bisections, &section_bisections, &frobenius_subdivisions,
            &max_rational_bits, &verify_n_identity, &require_frobenius))
        return NULL;

    RationalSequence alpha = {0}, beta = {0}, n = {0}, frame = {0}, map = {0};
    RationalText constant = {0}, critical[2] = {{0}, {0}}, ld = {0}, reach = {0};
    PyObject *critical_seq = NULL;
    spong_local_launch_result result;
    memset(&result, 0, sizeof(result));
    if (rational_sequence_from_object(alpha_obj, &alpha, "alpha must be nonempty") ||
        rational_sequence_from_object(beta_obj, &beta, "beta must be nonempty") ||
        rational_sequence_from_object(n_obj, &n, "n must be nonempty") ||
        rational_sequence_from_object(frame_obj, &frame, "frame must be a sequence") ||
        rational_sequence_from_object(map_obj, &map,
                                      "selected_map must be a sequence") ||
        rational_text_from_object(constant_obj, &constant) ||
        rational_text_from_object(ld_obj, &ld) ||
        rational_text_from_object(reach_obj, &reach))
        goto local_cleanup;
    if (frame.count != 4 || map.count != 6) {
        PyErr_SetString(PyExc_ValueError,
                        "frame and selected_map must have 4 and 6 entries");
        goto local_cleanup;
    }
    critical_seq = PySequence_Fast(critical_obj,
                                   "critical_b_interval must contain lower and upper");
    if (!critical_seq)
        goto local_cleanup;
    if (PySequence_Fast_GET_SIZE(critical_seq) != 2) {
        PyErr_SetString(PyExc_ValueError, "critical_b_interval must have length two");
        goto local_cleanup;
    }
    for (int i = 0; i < 2; i++)
        if (rational_text_from_object(PySequence_Fast_ITEMS(critical_seq)[i],
                                      &critical[i]))
            goto local_cleanup;
    int critical_source = !strcmp(source, "B")   ? SPONG_CRITICAL_ROOT_B
                          : !strcmp(source, "N") ? SPONG_CRITICAL_ROOT_N
                                                 : 0;
    if (!critical_source) {
        PyErr_SetString(PyExc_ValueError, "critical_source must be 'B' or 'N'");
        goto local_cleanup;
    }
    spong_exact_loss_pencil pencil = {
        alpha.input, (size_t)alpha.count, beta.input,    (size_t)beta.count,
        n.input,     (size_t)n.count,     constant.input};
    spong_local_launch_request request;
    memset(&request, 0, sizeof(request));
    request.critical_source = critical_source;
    request.orientation = orientation;
    request.critical_b.lower = critical[0].input;
    request.critical_b.upper = critical[1].input;
    for (int i = 0; i < 4; i++)
        request.frame[i] = frame.input[i];
    for (int i = 0; i < 6; i++)
        request.selected_map[i] = map.input[i];
    request.departing_eigenvalue = ld.input;
    request.desired_reach = reach.input;
    request.require_frobenius = (uint32_t)require_frobenius;
    spong_local_launch_policy policy = {
        (uint64_t)max_reach_halvings,     (uint64_t)max_slope_doublings,
        (uint64_t)tangent_bisections,     (uint64_t)section_bisections,
        (uint64_t)frobenius_subdivisions, (uint64_t)max_rational_bits,
        (uint32_t)verify_n_identity};
    Py_BEGIN_ALLOW_THREADS(void)
        spong_local_launch_decimal(&pencil, &request, &policy, &result);
    Py_END_ALLOW_THREADS PyObject *qreach = owned_rational_tuple(&result.reach);
    PyObject *slope = owned_rational_tuple(&result.cone_slope);
    PyObject *flow = owned_rational_tuple(&result.flow_margin);
    PyObject *lower = owned_rational_tuple(&result.lower_face_margin);
    PyObject *upper = owned_rational_tuple(&result.upper_face_margin);
    PyObject *tangent = owned_interval_tuple(&result.tangent_slope);
    PyObject *level = owned_rational_tuple(&result.section_level);
    PyObject *section_b = owned_interval_tuple(&result.section_b);
    PyObject *section_y = owned_interval_tuple(&result.section_y);
    PyObject *b_section_b = owned_rational_tuple(&result.b_section_b);
    PyObject *b_section_y = owned_interval_tuple(&result.b_section_y);
    PyObject *b_section_level = owned_interval_tuple(&result.b_section_level);
    if (!qreach || !slope || !flow || !lower || !upper || !tangent || !level ||
        !section_b || !section_y || !b_section_b || !b_section_y || !b_section_level) {
        Py_XDECREF(qreach);
        Py_XDECREF(slope);
        Py_XDECREF(flow);
        Py_XDECREF(lower);
        Py_XDECREF(upper);
        Py_XDECREF(tangent);
        Py_XDECREF(level);
        Py_XDECREF(section_b);
        Py_XDECREF(section_y);
        Py_XDECREF(b_section_b);
        Py_XDECREF(b_section_y);
        Py_XDECREF(b_section_level);
        goto local_cleanup;
    }
    PyObject *output = Py_BuildValue(
        "{s:i,s:s,s:i,s:s,s:i,s:i,s:I,s:I,s:I,s:i,"
        "s:N,s:N,s:N,s:N,s:N,s:N,s:N,s:N,s:N,s:N,s:N,s:N,"
        "s:{s:K,s:K,s:K,s:K,s:K,s:K,s:K,s:K,s:K,s:K}}",
        "status", (int)result.status, "status_name",
        spong_smale_status_name(result.status), "primary_reason",
        (int)result.primary_reason, "reason_name",
        spong_smale_reason_name(result.primary_reason), "orientation",
        result.orientation, "time_direction", result.time_direction, "validated",
        (unsigned int)result.validated, "cone_power", (unsigned int)result.cone_power,
        "b_section_validated", (unsigned int)result.b_section_validated, "b_direction",
        result.b_direction, "reach", qreach, "cone_slope", slope, "flow_margin", flow,
        "lower_face_margin", lower, "upper_face_margin", upper, "tangent_slope",
        tangent, "section_level", level, "section_b", section_b, "section_y", section_y,
        "b_section_b", b_section_b, "b_section_y", b_section_y, "b_section_level",
        b_section_level, "work", "input_rationals",
        (unsigned long long)result.work.input_rationals, "coefficient_intervals",
        (unsigned long long)result.work.coefficient_intervals, "interval_evaluations",
        (unsigned long long)result.work.interval_evaluations, "cone_tests",
        (unsigned long long)result.work.cone_tests, "reach_halvings",
        (unsigned long long)result.work.reach_halvings, "slope_doublings",
        (unsigned long long)result.work.slope_doublings, "tangent_bisections",
        (unsigned long long)result.work.tangent_bisections, "section_bisections",
        (unsigned long long)result.work.section_bisections, "section_retries",
        (unsigned long long)result.work.section_retries, "peak_rational_bits",
        (unsigned long long)result.work.peak_rational_bits);
    spong_local_launch_result_destroy(&result);
    Py_DECREF(critical_seq);
    for (int i = 0; i < 2; i++)
        rational_text_clear(&critical[i]);
    rational_text_clear(&constant);
    rational_text_clear(&ld);
    rational_text_clear(&reach);
    rational_sequence_clear(&alpha);
    rational_sequence_clear(&beta);
    rational_sequence_clear(&n);
    rational_sequence_clear(&frame);
    rational_sequence_clear(&map);
    return output;
local_cleanup:
    spong_local_launch_result_destroy(&result);
    Py_XDECREF(critical_seq);
    for (int i = 0; i < 2; i++)
        rational_text_clear(&critical[i]);
    rational_text_clear(&constant);
    rational_text_clear(&ld);
    rational_text_clear(&reach);
    rational_sequence_clear(&alpha);
    rational_sequence_clear(&beta);
    rational_sequence_clear(&n);
    rational_sequence_clear(&frame);
    rational_sequence_clear(&map);
    return NULL;
}

static PyTypeObject KernelType; /* defined below; needed for the check */

/*
 * continue_curve(kernel, C, b0, w0, flow, targets, cap_r, box, ds, ds0,
 *                shallow_gate, max_steps)
 *
 * One engine segment, entirely in C, with the GIL released for its duration.
 * That is the whole point of the entry point: it makes the SEGMENT rather
 * than the STEP the unit crossing the boundary, so branches can be traced
 * concurrently.
 *
 * targets is a flat sequence of 2N doubles, box is four, shallow_gate is None
 * or two.  Points come back as bytes -- packed (a, b) doubles -- which the
 * caller wraps with numpy.frombuffer; that avoids linking the numpy C API
 * for what is a straight memory handoff.
 *
 * A SPONG_CONT_DELEGATE return means the segment reached the centered-chart
 * rescue with a centered local available (the optional trailing int).  The
 * caller discards the points and re-runs the whole segment in
 * charts._continue_curve_python.  The trailing dict carries floor-ladder
 * rescue counts and the step_failure record, under engine_diag's names.
 */
static PyObject *native_continue_curve(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *kobj, *targets_obj, *box_obj, *gate_obj;
    double C, b0, w0, cap_r, ds, ds0;
    int flow;
    int centered_available = 0;
    int chart_order = 6;
    int recording = 0;
    Py_ssize_t max_steps;
    if (!PyArg_ParseTuple(args, "OdddiOdOddOn|iii", &kobj, &C, &b0, &w0, &flow,
                          &targets_obj, &cap_r, &box_obj, &ds, &ds0, &gate_obj,
                          &max_steps, &centered_available, &chart_order, &recording)) {
        return NULL;
    }
    if (chart_order != 4 && chart_order != 6) {
        PyErr_SetString(PyExc_ValueError, "chart_order must be 4 or 6");
        return NULL;
    }
    if (!PyObject_TypeCheck(kobj, &KernelType)) {
        PyErr_SetString(PyExc_TypeError, "first argument must be a Kernel");
        return NULL;
    }
    Kernel *k = (Kernel *)kobj;

    double *targets = NULL, *box = NULL, *gate = NULL;
    Py_ssize_t n_targets_flat = 0, n_box = 0, n_gate = 0;
    if (PySequence_Size(targets_obj) > 0) {
        if (copy_seq(targets_obj, &targets, &n_targets_flat) < 0)
            return NULL;
    }
    if (copy_seq(box_obj, &box, &n_box) < 0) {
        PyMem_Free(targets);
        return NULL;
    }
    if (n_box != 4) {
        PyMem_Free(targets);
        PyMem_Free(box);
        PyErr_SetString(PyExc_ValueError, "box must have four entries");
        return NULL;
    }
    if (gate_obj != Py_None) {
        if (copy_seq(gate_obj, &gate, &n_gate) < 0) {
            PyMem_Free(targets);
            PyMem_Free(box);
            return NULL;
        }
    }

    spong_continue_field field = {k->a,
                                  k->ap,
                                  k->app,
                                  k->b,
                                  k->bp,
                                  k->bpp,
                                  k->n,
                                  k->np,
                                  (size_t)k->na,
                                  (size_t)k->nap,
                                  (size_t)k->napp,
                                  (size_t)k->nb,
                                  (size_t)k->nbp,
                                  (size_t)k->nbpp,
                                  (size_t)k->nn,
                                  (size_t)k->nnp,
                                  C};

    spong_continue_result res;
    spong_trace trace = {0};
    double *points = NULL;
    size_t cap = 4096;
    int term = SPONG_CONT_NEED_CAPACITY;
    for (int attempt = 0; attempt < 3; attempt++) {
        double *grown = (double *)PyMem_Realloc(points, cap * 2 * sizeof(double));
        if (grown == NULL) {
            free(trace.records);
            PyMem_Free(points);
            PyMem_Free(targets);
            PyMem_Free(box);
            PyMem_Free(gate);
            return PyErr_NoMemory();
        }
        points = grown;
        trace.count = 0;
        Py_BEGIN_ALLOW_THREADS term = spong_continue_curve_recorded(
            &field, b0, w0, flow, targets, (size_t)(n_targets_flat / 2), cap_r, box, ds,
            ds0, gate, (size_t)max_steps, centered_available, chart_order, points, cap,
            &res, recording ? &trace : NULL);
        Py_END_ALLOW_THREADS if (term != SPONG_CONT_NEED_CAPACITY) break;
        cap = res.n_points + 64;
    }
    PyMem_Free(targets);
    PyMem_Free(box);
    PyMem_Free(gate);

    if (term == SPONG_CONT_NEED_CAPACITY) {
        free(trace.records);
        PyMem_Free(points);
        PyErr_SetString(PyExc_RuntimeError,
                        "continue_curve did not settle on a point capacity");
        return NULL;
    }
    if (trace.failed) { free(trace.records); PyMem_Free(points); return PyErr_NoMemory(); }
    PyObject *trace_blob = recording ? PyBytes_FromStringAndSize(
        (const char *)trace.records, (Py_ssize_t)(trace.count*sizeof(spong_dense))) : NULL;
    free(trace.records);
    if (recording && !trace_blob) { PyMem_Free(points); return NULL; }
    PyObject *blob = PyBytes_FromStringAndSize(
        (const char *)points, (Py_ssize_t)(res.n_points * 2 * sizeof(double)));
    PyMem_Free(points);
    if (blob == NULL) { Py_XDECREF(trace_blob); return NULL; }
    /* Diagnostics under the reference's engine_diag names: floor-ladder
     * rescue counts, and the step_failure record on that abort. */
    static const char *rescue_names[SPONG_RESCUE_COUNT] = {
        "floor_fallback_slow_gl4", "floor_fallback_slow_gl6", "floor_fallback_fast_gl4",
        "floor_fallback_fast_gl6", "normalized_gl8",          "normalized_gl6",
        "normalized_gl4",
    };
    PyObject *diag = PyDict_New();
    if (diag == NULL) {
        Py_XDECREF(trace_blob);
        Py_DECREF(blob);
        return NULL;
    }
    if (recording) {
        if (PyDict_SetItemString(diag, "trajectory_trace", trace_blob) < 0) {
            Py_DECREF(trace_blob); Py_DECREF(diag); Py_DECREF(blob); return NULL;
        }
        Py_DECREF(trace_blob);
    }
    for (int i = 0; i < SPONG_RESCUE_COUNT; i++) {
        if (res.rescues[i] == 0)
            continue;
        PyObject *v = PyLong_FromUnsignedLongLong((unsigned long long)res.rescues[i]);
        if (v == NULL || PyDict_SetItemString(diag, rescue_names[i], v) < 0) {
            Py_XDECREF(v);
            Py_DECREF(diag);
            Py_DECREF(blob);
            return NULL;
        }
        Py_DECREF(v);
    }
    if (res.term == SPONG_CONT_ABORT_STEP_FAILURE) {
        PyObject *fail = Py_BuildValue(
            "{sdsdsdsdsssdsdsdsi}", "b", res.fail_b, "w", res.fail_w, "cur",
            res.fail_cur, "ds", ds, "chart", res.fail_slow ? "slow" : "fast", "h",
            res.fail_h, "vb", res.fail_vb, "vw", res.fail_vw, "retry", res.fail_retry);
        if (fail == NULL || PyDict_SetItemString(diag, "step_failure", fail) < 0) {
            Py_XDECREF(fail);
            Py_DECREF(diag);
            Py_DECREF(blob);
            return NULL;
        }
        Py_DECREF(fail);
    }
    PyObject *out =
        Py_BuildValue("(iiiddKKNN)", res.term, res.delegate_reason, res.switches,
                      res.b_end, res.w_end, (unsigned long long)res.steps_taken,
                      (unsigned long long)res.steps_rejected, blob, diag);
    return out;
}

/*
 * potential_rate_segment(kernel, C, mode, a0, b0, targets, cap_r, box, ds,
 *                        n_levels, max_steps, critical, fraction,
 *                        primary_order, stop_level, clock, clock_rtol,
 *                        clock_atol, clock_start_level, clock_stop_level)
 *
 * One constant-potential-rate segment (spong/spong_potential.h), entirely
 * in C with the GIL released.  targets and critical are flat sequences of
 * 2N doubles (either may be empty), box is four.  Points come back as bytes
 * of packed (a, b) doubles, as continue_curve returns them.  The result
 * tuple carries every field of spong_potential_result.
 */
static PyObject *native_potential_rate_segment(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *kobj, *targets_obj, *box_obj, *critical_obj;
    double C, a0, b0, cap_r, ds, fraction;
    double stop_level = INFINITY;
    double clock_rtol = 0.0, clock_atol = 0.0;
    double clock_start_level = NAN, clock_stop_level = NAN;
    int mode, primary_order, clock = 0;
    int recording = 0;
    Py_ssize_t n_levels, max_steps;
    if (!PyArg_ParseTuple(args, "OdiddOdOdnnOdi|diddddi", &kobj, &C, &mode, &a0, &b0,
                          &targets_obj, &cap_r, &box_obj, &ds, &n_levels, &max_steps,
                          &critical_obj, &fraction, &primary_order, &stop_level, &clock,
                          &clock_rtol, &clock_atol, &clock_start_level,
                          &clock_stop_level, &recording)) {
        return NULL;
    }
    if (!PyObject_TypeCheck(kobj, &KernelType)) {
        PyErr_SetString(PyExc_TypeError, "first argument must be a Kernel");
        return NULL;
    }
    Kernel *k = (Kernel *)kobj;
    double *targets = NULL, *box = NULL, *critical = NULL;
    Py_ssize_t n_targets_flat = 0, n_box = 0, n_critical_flat = 0;
    if (PySequence_Size(targets_obj) > 0) {
        if (copy_seq(targets_obj, &targets, &n_targets_flat) < 0)
            return NULL;
    }
    if (copy_seq(box_obj, &box, &n_box) < 0) {
        PyMem_Free(targets);
        return NULL;
    }
    if (n_box != 4) {
        PyMem_Free(targets);
        PyMem_Free(box);
        PyErr_SetString(PyExc_ValueError, "box must have four entries");
        return NULL;
    }
    if (PySequence_Size(critical_obj) > 0) {
        if (copy_seq(critical_obj, &critical, &n_critical_flat) < 0) {
            PyMem_Free(targets);
            PyMem_Free(box);
            return NULL;
        }
    }
    spong_field field = kernel_field(k);
    field.C = C;
    spong_potential_request req;
    memset(&req, 0, sizeof(req));
    req.mode = mode;
    req.a0 = a0;
    req.b0 = b0;
    req.targets = targets;
    req.n_targets = (size_t)(n_targets_flat / 2);
    req.cap_r = cap_r;
    for (int i = 0; i < 4; i++)
        req.box[i] = box[i];
    req.ds = ds;
    req.n_levels = (size_t)n_levels;
    req.max_steps = (size_t)max_steps;
    req.critical = critical;
    req.n_critical = (size_t)(n_critical_flat / 2);
    req.critical_step_fraction = fraction;
    req.primary_order = primary_order;
    req.stop_level = stop_level;
    req.clock = clock;
    req.clock_rtol = clock_rtol;
    req.clock_atol = clock_atol;
    req.clock_start_level = clock_start_level;
    req.clock_stop_level = clock_stop_level;

    spong_potential_result res;
    spong_trace trace = {0};
    double *points = NULL;
    size_t cap = 4096;
    int term = SPONG_POT_NEED_CAPACITY;
    for (int attempt = 0; attempt < 3; attempt++) {
        double *grown = (double *)PyMem_Realloc(points, cap * 2 * sizeof(double));
        if (grown == NULL) {
            free(trace.records);
            PyMem_Free(points);
            PyMem_Free(targets);
            PyMem_Free(box);
            PyMem_Free(critical);
            return PyErr_NoMemory();
        }
        points = grown;
        trace.count = 0;
        Py_BEGIN_ALLOW_THREADS term =
            spong_potential_rate_segment_recorded(&field, &req, points, cap, &res, recording ? &trace : NULL);
        Py_END_ALLOW_THREADS if (term != SPONG_POT_NEED_CAPACITY) break;
        cap = res.n_points + 64;
    }
    PyMem_Free(targets);
    PyMem_Free(box);
    PyMem_Free(critical);
    if (term < 0) {
        free(trace.records);
        PyMem_Free(points);
        PyErr_SetString(PyExc_ValueError, "potential_rate_segment: bad request");
        return NULL;
    }
    if (term == SPONG_POT_NEED_CAPACITY) {
        free(trace.records);
        PyMem_Free(points);
        PyErr_SetString(PyExc_RuntimeError,
                        "potential_rate_segment did not settle on a capacity");
        return NULL;
    }
    if (trace.failed) { free(trace.records); PyMem_Free(points); return PyErr_NoMemory(); }
    PyObject *trace_blob = recording ? PyBytes_FromStringAndSize(
        (const char *)trace.records, (Py_ssize_t)(trace.count*sizeof(spong_dense))) : NULL;
    free(trace.records);
    if (recording && !trace_blob) { PyMem_Free(points); return NULL; }
    PyObject *blob = PyBytes_FromStringAndSize(
        (const char *)points, (Py_ssize_t)(res.n_points * 2 * sizeof(double)));
    PyMem_Free(points);
    if (blob == NULL) { Py_XDECREF(trace_blob); return NULL; }
    PyObject *out = Py_BuildValue(
        "(iddiddddKKKKKKdddddKKiiN)", res.term, res.a_end, res.b_end, res.captured,
        res.captured_a, res.captured_b, res.event_level, res.level_step,
        (unsigned long long)res.accepted, (unsigned long long)res.rejected,
        (unsigned long long)res.critical_capped,
        (unsigned long long)res.arclength_steps, (unsigned long long)res.gl8_attempted,
        (unsigned long long)res.gl8_accepted, res.max_richardson,
        res.max_interpolation_error, res.tau, res.max_clock_error,
        res.max_clock_error_ratio, (unsigned long long)res.clock_rejected,
        (unsigned long long)res.clock_steps, res.clock_started, res.clock_available,
        blob);
    if (!recording) return out;
    if (!out) { Py_DECREF(trace_blob); return NULL; }
    PyObject *extra = PyTuple_Pack(1, trace_blob);
    Py_DECREF(trace_blob);
    if (!extra) { Py_DECREF(out); return NULL; }
    PyObject *joined = PySequence_Concat(out, extra);
    Py_DECREF(out); Py_DECREF(extra); return joined;
}

/*
 * centered_arrival(local_kernel, a0, b0, at, bt, center_a, center_b,
 *                  slow, fast, cap_r, max_steps, turn_reject,
 *                  primary_order, clock, clock_started,
 *                  clock_start_value, clock_stop_value)
 *
 * The centered raw arrival (spong/spong_arrival.h) entirely in C with the
 * GIL released.  Points come back as bytes of packed (a, b) doubles in
 * physical coordinates.  The result tuple carries every field of
 * spong_arrival_result.
 */
static PyObject *native_centered_arrival(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *kobj;
    spong_arrival_request req;
    memset(&req, 0, sizeof(req));
    req.clock_start_value = req.clock_stop_value = NAN;
    int recording = 0, bridge = 0;
    spong_arrival_bridge_diagnostics bd;
    Py_ssize_t max_steps;
    if (!PyArg_ParseTuple(args, "Odddddddddndi|iiddii", &kobj, &req.a0, &req.b0, &req.at,
                          &req.bt, &req.center_a, &req.center_b, &req.slow, &req.fast,
                          &req.cap_r, &max_steps, &req.turn_reject, &req.primary_order,
                          &req.clock, &req.clock_started, &req.clock_start_value,
                          &req.clock_stop_value, &recording, &bridge)) {
        return NULL;
    }
    if(bridge && (!recording || req.clock)) {PyErr_SetString(PyExc_ValueError,"bridge requires recording and clock disabled");return NULL;}
    if (!PyObject_TypeCheck(kobj, &LocalKernelType)) {
        PyErr_SetString(PyExc_TypeError, "first argument must be a LocalKernel");
        return NULL;
    }
    req.max_steps = max_steps < 0 ? 0 : (size_t)max_steps;
    const spong_jet *jet = &((LocalKernel *)kobj)->jet;
    spong_arrival_result res;
    spong_trace trace = {0};
    double *points = NULL;
    size_t cap = 1024;
    int term = SPONG_ARR_NEED_CAPACITY;
    for (int attempt = 0; attempt < 3; attempt++) {
        double *grown = (double *)PyMem_Realloc(points, cap * 2 * sizeof(double));
        if (grown == NULL) {
            free(trace.records);
            PyMem_Free(points);
            return PyErr_NoMemory();
        }
        points = grown;
        trace.count = 0;
        Py_BEGIN_ALLOW_THREADS term =
            bridge ? spong_centered_arrival_bridge_recorded(jet, &req, points, cap, &res, &trace, &bd)
                   : spong_centered_arrival_recorded(jet, &req, points, cap, &res, recording ? &trace : NULL);
        Py_END_ALLOW_THREADS if (term != SPONG_ARR_NEED_CAPACITY) break;
        cap = res.n_points + 64;
    }
    if (term < 0) {
        free(trace.records);
        PyMem_Free(points);
        PyErr_SetString(PyExc_ValueError, "centered_arrival: bad request");
        return NULL;
    }
    if (term == SPONG_ARR_NEED_CAPACITY) {
        free(trace.records);
        PyMem_Free(points);
        PyErr_SetString(PyExc_RuntimeError,
                        "centered_arrival did not settle on a capacity");
        return NULL;
    }
    if (trace.failed) { free(trace.records); PyMem_Free(points); return PyErr_NoMemory(); }
    PyObject *trace_blob = recording ? PyBytes_FromStringAndSize(
        (const char *)trace.records, (Py_ssize_t)(trace.count*sizeof(spong_dense))) : NULL;
    free(trace.records);
    if (recording && !trace_blob) { PyMem_Free(points); return NULL; }
    PyObject *blob = PyBytes_FromStringAndSize(
        (const char *)points, (Py_ssize_t)(res.n_points * 2 * sizeof(double)));
    PyMem_Free(points);
    if (blob == NULL) { Py_XDECREF(trace_blob); return NULL; }
    PyObject *out = Py_BuildValue(
        "(iddKKKKKddddKiiN)", res.term, res.a_end, res.b_end,
        (unsigned long long)res.accepted, (unsigned long long)res.rejected,
        (unsigned long long)res.turn_rejected, (unsigned long long)res.gl8_attempted,
        (unsigned long long)res.gl8_accepted, res.max_richardson, res.finish_radius,
        res.spectral_ratio, res.tau, (unsigned long long)res.clock_steps,
        res.clock_started, res.clock_available, blob);
    if (!recording) return out;
    if (!out) { Py_DECREF(trace_blob); return NULL; }
    PyObject *diag = bridge ? Py_BuildValue("{s:K,s:K,s:K,s:K,s:K,s:K,s:K,s:K}",
        "step_failures",(unsigned long long)bd.step_failures,
        "loss_rejections",(unsigned long long)bd.loss_rejections,
        "richardson_rejections",(unsigned long long)bd.richardson_rejections,
        "zero_progress",(unsigned long long)bd.zero_progress,
        "anchor_retained",(unsigned long long)bd.anchor_retained,
        "exact_loss_checks",(unsigned long long)bd.exact_loss_checks,
        "exact_loss_decreases",(unsigned long long)bd.exact_loss_decreases,
        "time_step_grows",(unsigned long long)bd.time_step_grows) : NULL;
    if(bridge && !diag) {Py_DECREF(trace_blob);Py_DECREF(out);return NULL;}
    PyObject *extra = bridge ? PyTuple_Pack(2, trace_blob, diag) : PyTuple_Pack(1, trace_blob);
    Py_XDECREF(diag);
    Py_DECREF(trace_blob);
    if (!extra) { Py_DECREF(out); return NULL; }
    PyObject *joined = PySequence_Concat(out, extra);
    Py_DECREF(out); Py_DECREF(extra); return joined;
}

static PyObject *native_orient2d_exact(PyObject *self, PyObject *args) {
    (void)self;
    double ax, ay, bx, by, cx, cy;
    if (!PyArg_ParseTuple(args, "dddddd", &ax, &ay, &bx, &by, &cx, &cy))
        return NULL;
    return PyLong_FromLong(spong_orient2d_exact(ax, ay, bx, by, cx, cy));
}

static PyObject *native_segments_cross_exact(PyObject *self, PyObject *args) {
    (void)self;
    double ax, ay, bx, by, cx, cy, dx, dy;
    if (!PyArg_ParseTuple(args, "dddddddd", &ax, &ay, &bx, &by, &cx, &cy, &dx, &dy))
        return NULL;
    return PyLong_FromLong(spong_segments_cross_exact(ax, ay, bx, by, cx, cy, dx, dy));
}

static PyObject *native_chord_rejections(PyObject *self, PyObject *args) {
    int reset = 0;
    (void)self;
    if (!PyArg_ParseTuple(args, "|p", &reset))
        return NULL;
    return PyLong_FromUnsignedLong(spong_chord_rejections(reset));
}

#include "_native_rheostat.inc"
#include "_native_analytic_arrival.inc"
#include "_native_precision_bridge.inc"
#include "_native_fence.inc"
#include "_native_wall_bracket.inc"

static PyObject *native_local_solve2(PyObject *self, PyObject *args) {
    (void)self;
    double matrix[4], rhs[2], solution[2];
    if (!PyArg_ParseTuple(args, "dddddd", &matrix[0], &matrix[1], &matrix[2],
                          &matrix[3], &rhs[0], &rhs[1])) return NULL;
    if (spong_local_solve2(matrix, rhs, solution) != 0) {
        PyErr_SetString(PyExc_FloatingPointError, "unresolved local 2x2 system");
        return NULL;
    }
    return Py_BuildValue("(dd)", solution[0], solution[1]);
}

static PyMethodDef module_methods[] = {
    {"wall_bracket", native_wall_bracket, METH_VARARGS,
     "Check a wall bracket by exact dyadic launch and Taylor transport."},
    {"wall_shot_packets", native_wall_shot_packets, METH_VARARGS,
     "Generate exact dyadic endpoint shot packets for independent replay."},
    {"wall_uniform_packets", native_wall_uniform_packets, METH_VARARGS,
     "Generate two candidate wall shots over the original parameter interval."},
    {"arrival_chart", native_arrival_chart, METH_VARARGS, "Build an immutable GMP minimum-entry chart."},
    {"precision_bridge", native_precision_bridge, METH_VARARGS, "Propose high-precision Radau bridge cubics."},
    {"arrival_match", native_arrival_match, METH_VARARGS, "Match and evaluate a native analytic arrival proposal."},
    {"local_solve2", native_local_solve2, METH_VARARGS,
     "Native equilibrated, pivoted 2x2 solve with a backward-error check."},
    {"chord_rejections", native_chord_rejections, METH_VARARGS,
     "Steps refused by the chord-realisation gate; chord_rejections(True) "
     "reads and zeroes. Process-wide and atomic across worker threads."},
    {"rheostat_create", native_rheostat_create, METH_VARARGS, "Create a native numerical rheostat context."},
    {"rheostat_pair_locate", native_rheostat_pair_locate, METH_VARARGS, "Native bounded two-connection solver."},
    {"rheostat_launch", native_rheostat_launch, METH_VARARGS, "Native launch germs for numerical display shots."},
    {"rheostat_evaluate", native_rheostat_evaluate, METH_VARARGS, "Evaluate a numerical section gap and sensitivity."},
    {"rheostat_locate_seeded", native_rheostat_locate_seeded, METH_VARARGS, "Rebracket a legacy numerical wall seed."},
    {"rheostat_locate", native_rheostat_locate, METH_VARARGS, "Locate a numerical wall in a bracket."},
    {"orient2d_exact", native_orient2d_exact, METH_VARARGS,
     "Exact sign of the orientation determinant of three binary64 points."},
    {"segments_cross_exact", native_segments_cross_exact, METH_VARARGS,
     "Exact segment crossing test: 1 cross, 0 no, -1 degenerate."},
    {"polynomial_sign_unit", native_polynomial_sign_unit, METH_VARARGS,
     "polynomial_sign_unit(coefficients, max_depth=10): exact sign on [0, 1] "
     "of an ascending rational polynomial: 1, -1, 0 (vanishes or changes "
     "sign), or None when undecided at max_depth."},
    {"resolution_preflight", native_resolution_preflight, METH_VARARGS,
     "Apply the shared C resolution policy to exact-Morse measurements."},
    {"resolution_finalize", native_resolution_finalize, METH_VARARGS,
     "Map a geometry certificate to the shared terminal resolution state."},
    {"level_normal_reference", native_level_normal_reference, METH_VARARGS,
     "Exact midpoint level-normal alignment and loss-direction measurements."},
    {"topology_decide", native_topology_decide, METH_VARARGS,
     "Reduce topology evidence to the shared certificate outcome."},
    {"sturm_analyze", native_sturm_analyze, METH_VARARGS,
     "Exact GMP Sturm analysis of an integer polynomial."},
    {"sturm_count_interval", native_sturm_count_interval, METH_VARARGS,
     "Exact GMP distinct-root count on a rational interval."},
    {"polynomial_gcd", native_polynomial_gcd, METH_VARARGS,
     "Primitive integer gcd of two integer polynomials, exact in GMP."},
    {"poincare_pullback", native_poincare_pullback, METH_VARARGS,
     "Compose a Poincare chart in high precision and round once."},
    {"b_parameter_handoff", (PyCFunction)(void (*)(void))native_b_parameter_handoff,
     METH_VARARGS | METH_KEYWORDS,
     "Validate an exact GMP y(b) tube and target-fibre projection."},
    {"sheet_flow_tube", (PyCFunction)(void (*)(void))native_sheet_flow_tube,
     METH_VARARGS | METH_KEYWORDS,
     "Validate an exact GMP b(level) tube after fibre projection."},
    {"local_launch", (PyCFunction)(void (*)(void))native_local_launch,
     METH_VARARGS | METH_KEYWORDS,
     "Validate an exact GMP Poincare/Frobenius local launch."},
    {"continue_curve", native_continue_curve, METH_VARARGS,
     "One engine segment of the continuation dispatcher, GIL released."},
    {"potential_rate_segment", native_potential_rate_segment, METH_VARARGS,
     "One constant-potential-rate segment (prefix, level event or ascent), "
     "GIL released."},
    {"centered_arrival", native_centered_arrival, METH_VARARGS,
     "The centered raw arrival to a target minimum, GIL released."},
    {NULL, NULL, 0, NULL}};

static PyTypeObject KernelType = {
    PyVarObject_HEAD_INIT(NULL, 0).tp_name = "spong._native.Kernel",
    .tp_basicsize = sizeof(Kernel),
    .tp_dealloc = (destructor)Kernel_dealloc,
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Native scalar portrait kernel.",
    .tp_methods = Kernel_methods,
    .tp_init = (initproc)Kernel_init,
    .tp_new = PyType_GenericNew,
};

static PyModuleDef module = {
    PyModuleDef_HEAD_INIT,
    .m_name = "spong._native",
    .m_doc = "Optional native scalar kernels for spong.",
    .m_size = -1,
    .m_methods = module_methods,
};

PyMODINIT_FUNC PyInit__native(void) {
    PyObject *m;
    if (PyType_Ready(&KernelType) < 0) {
        return NULL;
    }
    if (PyType_Ready(&LocalKernelType) < 0)
        return NULL;
    if (PyType_Ready(&NativeSturmPlanType) < 0)
        return NULL;
    if (PyType_Ready(&NativeFencePlanType) < 0)
        return NULL;
    if (PyType_Ready(&NativeLadderType) < 0)
        return NULL;
    if (PyType_Ready(&NativeContactScanType) < 0)
        return NULL;
    m = PyModule_Create(&module);
    if (m == NULL) {
        return NULL;
    }
    Py_INCREF(&KernelType);
    if (PyModule_AddObject(m, "Kernel", (PyObject *)&KernelType) < 0) {
        Py_DECREF(&KernelType);
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(&LocalKernelType);
    if (PyModule_AddObject(m, "LocalKernel", (PyObject *)&LocalKernelType) < 0) {
        Py_DECREF(&LocalKernelType);
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(&NativeSturmPlanType);
    if (PyModule_AddObject(m, "SturmPlan", (PyObject *)&NativeSturmPlanType) < 0) {
        Py_DECREF(&NativeSturmPlanType);
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(&NativeContactScanType);
    if (PyModule_AddObject(m, "ContactScan", (PyObject *)&NativeContactScanType) < 0) {
        Py_DECREF(&NativeContactScanType);
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(&NativeFencePlanType);
    if (PyModule_AddObject(m, "FencePlan", (PyObject *)&NativeFencePlanType) < 0) {
        Py_DECREF(&NativeFencePlanType);
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(&NativeLadderType);
    if (PyModule_AddObject(m, "Ladder", (PyObject *)&NativeLadderType) < 0) {
        Py_DECREF(&NativeLadderType);
        Py_DECREF(m);
        return NULL;
    }
#define ADD_NATIVE_CONSTANT(name)                                                      \
    do {                                                                               \
        if (PyModule_AddIntConstant(m, #name, (long)(name)) < 0) {                     \
            Py_DECREF(m);                                                              \
            return NULL;                                                               \
        }                                                                              \
    } while (0)
    ADD_NATIVE_CONSTANT(SPONG_RESOLUTION_PROCEED);
    ADD_NATIVE_CONSTANT(SPONG_CERTIFIED_NON_MORSE);
    ADD_NATIVE_CONSTANT(SPONG_MORSE_NUMERICALLY_UNRESOLVED);
    ADD_NATIVE_CONSTANT(SPONG_CERTIFIED_PORTRAIT);
    ADD_NATIVE_CONSTANT(SPONG_REASON_NONE);
    ADD_NATIVE_CONSTANT(SPONG_REASON_EXACT_NON_MORSE);
    ADD_NATIVE_CONSTANT(SPONG_REASON_MODEL_HYPOTHESIS);
    ADD_NATIVE_CONSTANT(SPONG_REASON_ROOT_COLLISION_MARGIN);
    ADD_NATIVE_CONSTANT(SPONG_REASON_HESSIAN_RESOLUTION);
    ADD_NATIVE_CONSTANT(SPONG_REASON_LOCAL_NONLINEARITY);
    ADD_NATIVE_CONSTANT(SPONG_REASON_BINARY64_COORDINATE_COLLISION);
    ADD_NATIVE_CONSTANT(SPONG_REASON_ARITHMETIC_FAILURE);
    ADD_NATIVE_CONSTANT(SPONG_REASON_BRANCH_ABORT);
    ADD_NATIVE_CONSTANT(SPONG_REASON_TOPOLOGY_UNRESOLVED);
    ADD_NATIVE_CONSTANT(SPONG_POLICY_ROOT_COLLISION);
    ADD_NATIVE_CONSTANT(SPONG_POLICY_HESSIAN_CONDITION);
    ADD_NATIVE_CONSTANT(SPONG_POLICY_LOCAL_GAMMA);
    ADD_NATIVE_CONSTANT(SPONG_POLICY_DISTINCT_BINARY64);
    ADD_NATIVE_CONSTANT(SPONG_ABI_VERSION);
    ADD_NATIVE_CONSTANT(SPONG_EXACT_OK);
    ADD_NATIVE_CONSTANT(SPONG_EXACT_INVALID_ARGUMENT);
    ADD_NATIVE_CONSTANT(SPONG_EXACT_ALLOCATION_FAILURE);
    ADD_NATIVE_CONSTANT(SPONG_EXACT_PARSE_FAILURE);
    ADD_NATIVE_CONSTANT(SPONG_EXACT_WORK_LIMIT);
    ADD_NATIVE_CONSTANT(SPONG_EXACT_INTERNAL_FAILURE);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_OK);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_INVALID_ARGUMENT);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_PARSE_FAILURE);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_ALLOCATION_FAILURE);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_WORK_LIMIT);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_MODEL_IDENTITY_FAILURE);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_PROPOSAL_NONMONOTONE);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_TUBE_UNRESOLVED);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_TARGET_UNBRACKETED);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_PROJECTION_UNRESOLVED);
    ADD_NATIVE_CONSTANT(SPONG_SMALE_INTERNAL_FAILURE);
#undef ADD_NATIVE_CONSTANT
    return m;
}
