/* Binding of spong/spong_fence.h: exact fence tests.  Rationals cross as
 * decimal numerator and denominator texts taken from Python ints or
 * Fractions (anything with exact .numerator and .denominator); binary64
 * values cross as doubles and are taken exactly on the C side. */
#include "spong/spong_fence.h"
#include "spong/spong_ladder.h"

static PyTypeObject KernelType;      /* defined in _native.c, after this file */

typedef struct {
    PyObject_HEAD spong_fence_plan *plan;
    unsigned long long tests;
    unsigned long long pieces;
    unsigned long long unresolved;
    unsigned long long peak_bits;
} NativeFencePlan;

typedef struct {
    const char **num;
    const char **den;
    PyObject **owned;      /* 2 n text objects keeping num and den alive */
    Py_ssize_t n;
} fence_rationals;

static void fence_rationals_release(fence_rationals *r) {
    if (r->owned != NULL)
        for (Py_ssize_t i = 0; i < 2 * r->n; ++i)
            Py_XDECREF(r->owned[i]);
    PyMem_Free((void *)r->num);
    PyMem_Free((void *)r->den);
    PyMem_Free(r->owned);
    memset(r, 0, sizeof(*r));
}

static int fence_rational_text(PyObject *value, PyObject **owned,
                               const char **num, const char **den) {
    PyObject *numerator = PyObject_GetAttrString(value, "numerator");
    PyObject *denominator = PyObject_GetAttrString(value, "denominator");
    int result = -1;
    if (numerator != NULL && denominator != NULL) {
        owned[0] = PyObject_Str(numerator);
        owned[1] = PyObject_Str(denominator);
        if (owned[0] != NULL && owned[1] != NULL) {
            *num = PyUnicode_AsUTF8(owned[0]);
            *den = PyUnicode_AsUTF8(owned[1]);
            if (*num != NULL && *den != NULL)
                result = 0;
        }
    }
    Py_XDECREF(numerator);
    Py_XDECREF(denominator);
    return result;
}

/* A sequence of exact rationals as texts; at least min_count entries. */
static int fence_rationals_from(PyObject *obj, fence_rationals *r,
                                const char *what, Py_ssize_t min_count) {
    memset(r, 0, sizeof(*r));
    PyObject *seq = PySequence_Fast(obj, what);
    if (seq == NULL)
        return -1;
    Py_ssize_t n = PySequence_Fast_GET_SIZE(seq);
    if (n < min_count) {
        Py_DECREF(seq);
        PyErr_Format(PyExc_ValueError, "%s: too few coefficients", what);
        return -1;
    }
    size_t slots = (size_t)(n > 0 ? n : 1);
    r->num = (const char **)PyMem_Calloc(slots, sizeof(char *));
    r->den = (const char **)PyMem_Calloc(slots, sizeof(char *));
    r->owned = (PyObject **)PyMem_Calloc(2 * slots, sizeof(PyObject *));
    r->n = n;
    if (r->num == NULL || r->den == NULL || r->owned == NULL) {
        Py_DECREF(seq);
        fence_rationals_release(r);
        PyErr_NoMemory();
        return -1;
    }
    PyObject **items = PySequence_Fast_ITEMS(seq);
    for (Py_ssize_t i = 0; i < n; ++i) {
        if (fence_rational_text(items[i], r->owned + 2 * i, &r->num[i],
                                &r->den[i]) != 0) {
            Py_DECREF(seq);
            fence_rationals_release(r);
            if (!PyErr_Occurred())
                PyErr_Format(PyExc_TypeError, "%s: exact rationals required", what);
            return -1;
        }
    }
    Py_DECREF(seq);
    return 0;
}

static PyObject *fence_refused(int status) {
    PyErr_Format(status == SPONG_EXACT_INVALID_ARGUMENT ||
                     status == SPONG_EXACT_PARSE_FAILURE
                     ? PyExc_ValueError : PyExc_ArithmeticError,
                 "native fence test refused with status %d", status);
    return NULL;
}

static PyObject *fence_sign_object(const spong_fence_sign *sign) {
    if (!sign->resolved)
        Py_RETURN_NONE;
    return PyLong_FromLong((long)sign->sign);
}

static void fence_account(NativeFencePlan *self, const spong_fence_sign *sign) {
    ++self->tests;
    self->pieces += sign->pieces;
    if (!sign->resolved)
        ++self->unresolved;
    if (sign->peak_coefficient_bits > self->peak_bits)
        self->peak_bits = sign->peak_coefficient_bits;
}

static void NativeFencePlan_dealloc(NativeFencePlan *self) {
    spong_fence_plan_destroy(self->plan);
    self->plan = NULL;
    Py_TYPE(self)->tp_free((PyObject *)self);
}

static int NativeFencePlan_init(NativeFencePlan *self, PyObject *args,
                                PyObject *kwds) {
    PyObject *a, *a_den, *b, *b_den;
    static char *kwlist[] = {"a_numerators", "a_denominator", "b_numerators",
                             "b_denominator", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "OOOO", kwlist, &a, &a_den, &b,
                                     &b_den))
        return -1;
    fence_rationals ra, rb;
    PyObject *owned[2] = {NULL, NULL};
    const char *da = NULL, *db = NULL;
    int result = -1;
    if (fence_rationals_from(a, &ra, "a_numerators", 1) != 0)
        return -1;
    if (fence_rationals_from(b, &rb, "b_numerators", 1) != 0) {
        fence_rationals_release(&ra);
        return -1;
    }
    for (Py_ssize_t i = 0; i < ra.n; ++i)
        if (strcmp(ra.den[i], "1") != 0) {
            PyErr_SetString(PyExc_TypeError, "a_numerators must be integers");
            goto cleanup;
        }
    for (Py_ssize_t i = 0; i < rb.n; ++i)
        if (strcmp(rb.den[i], "1") != 0) {
            PyErr_SetString(PyExc_TypeError, "b_numerators must be integers");
            goto cleanup;
        }
    owned[0] = PyObject_Str(a_den);
    owned[1] = PyObject_Str(b_den);
    if (owned[0] == NULL || owned[1] == NULL)
        goto cleanup;
    da = PyUnicode_AsUTF8(owned[0]);
    db = PyUnicode_AsUTF8(owned[1]);
    if (da == NULL || db == NULL)
        goto cleanup;
    spong_fence_plan_destroy(self->plan);
    self->plan = NULL;
    self->tests = self->pieces = self->unresolved = self->peak_bits = 0;
    int status = spong_fence_plan_create_decimal(
        ra.num, (size_t)ra.n, da, rb.num, (size_t)rb.n, db, &self->plan);
    if (status != SPONG_EXACT_OK) {
        fence_refused(status);
        goto cleanup;
    }
    result = 0;
cleanup:
    Py_XDECREF(owned[0]);
    Py_XDECREF(owned[1]);
    fence_rationals_release(&ra);
    fence_rationals_release(&rb);
    return result;
}

static PyObject *NativeFencePlan_hermite(NativeFencePlan *self, PyObject *args) {
    double p0[2], m0[2], p1[2], m1[2];
    unsigned int depth = 10;
    if (!PyArg_ParseTuple(args, "dddddddd|I", &p0[0], &p0[1], &m0[0], &m0[1],
                          &p1[0], &p1[1], &m1[0], &m1[1], &depth))
        return NULL;
    if (self->plan == NULL) {
        PyErr_SetString(PyExc_ValueError, "fence plan is not initialised");
        return NULL;
    }
    spong_fence_policy policy = {(uint32_t)depth, 0};
    spong_fence_sign cross, dot;
    int status;
    Py_BEGIN_ALLOW_THREADS status = spong_fence_plan_hermite_signs(
        self->plan, p0, m0, p1, m1, &policy, &cross, &dot);
    Py_END_ALLOW_THREADS
    if (status != SPONG_EXACT_OK)
        return fence_refused(status);
    fence_account(self, &cross);
    fence_account(self, &dot);
    PyObject *c = fence_sign_object(&cross), *d = fence_sign_object(&dot);
    if (c == NULL || d == NULL) {
        Py_XDECREF(c);
        Py_XDECREF(d);
        return NULL;
    }
    return Py_BuildValue("(NN)", c, d);
}

/* forms: a sequence of ("cross",), ("dot",), ("linear", w0, w1),
 * ("cone", w0, w1, k). */
static PyObject *NativeFencePlan_arc(NativeFencePlan *self, PyObject *args) {
    PyObject *pa, *pb, *forms;
    unsigned int depth = 10;
    if (!PyArg_ParseTuple(args, "OOO|I", &pa, &pb, &forms, &depth))
        return NULL;
    if (self->plan == NULL) {
        PyErr_SetString(PyExc_ValueError, "fence plan is not initialised");
        return NULL;
    }
    fence_rationals ra, rb;
    if (fence_rationals_from(pa, &ra, "pa", 1) != 0)
        return NULL;
    if (fence_rationals_from(pb, &rb, "pb", 1) != 0) {
        fence_rationals_release(&ra);
        return NULL;
    }
    PyObject *result = NULL;
    PyObject *fseq = PySequence_Fast(forms, "forms must be a sequence");
    Py_ssize_t nq = fseq != NULL ? PySequence_Fast_GET_SIZE(fseq) : 0;
    size_t slots = (size_t)(nq > 0 ? nq : 1);
    spong_fence_query *queries =
        (spong_fence_query *)PyMem_Calloc(slots, sizeof(spong_fence_query));
    spong_fence_sign *signs =
        (spong_fence_sign *)PyMem_Calloc(slots, sizeof(spong_fence_sign));
    PyObject **owned = (PyObject **)PyMem_Calloc(6 * slots, sizeof(PyObject *));
    if (fseq == NULL)
        goto cleanup;
    if (queries == NULL || signs == NULL || owned == NULL) {
        PyErr_NoMemory();
        goto cleanup;
    }
    for (Py_ssize_t i = 0; i < nq; ++i) {
        PyObject *form = PySequence_Fast(PySequence_Fast_GET_ITEM(fseq, i),
                                         "a form must be a sequence");
        if (form == NULL)
            goto cleanup;
        Py_ssize_t len = PySequence_Fast_GET_SIZE(form);
        PyObject *name = len > 0 ? PySequence_Fast_GET_ITEM(form, 0) : NULL;
        spong_fence_query *q = &queries[i];
        int ok = 0;
        if (name != NULL && PyUnicode_Check(name)) {
            if (PyUnicode_CompareWithASCIIString(name, "cross") == 0 && len == 1) {
                q->form = SPONG_FENCE_CROSS;
                ok = 1;
            } else if (PyUnicode_CompareWithASCIIString(name, "dot") == 0 &&
                       len == 1) {
                q->form = SPONG_FENCE_DOT;
                ok = 1;
            } else if (PyUnicode_CompareWithASCIIString(name, "linear") == 0 &&
                       len == 3) {
                q->form = SPONG_FENCE_LINEAR;
                ok = fence_rational_text(PySequence_Fast_GET_ITEM(form, 1),
                                         owned + 6 * i, &q->w0_numerator,
                                         &q->w0_denominator) == 0 &&
                     fence_rational_text(PySequence_Fast_GET_ITEM(form, 2),
                                         owned + 6 * i + 2, &q->w1_numerator,
                                         &q->w1_denominator) == 0;
            } else if (PyUnicode_CompareWithASCIIString(name, "cone") == 0 &&
                       len == 4) {
                q->form = SPONG_FENCE_CONE;
                ok = fence_rational_text(PySequence_Fast_GET_ITEM(form, 1),
                                         owned + 6 * i, &q->w0_numerator,
                                         &q->w0_denominator) == 0 &&
                     fence_rational_text(PySequence_Fast_GET_ITEM(form, 2),
                                         owned + 6 * i + 2, &q->w1_numerator,
                                         &q->w1_denominator) == 0 &&
                     fence_rational_text(PySequence_Fast_GET_ITEM(form, 3),
                                         owned + 6 * i + 4, &q->k_numerator,
                                         &q->k_denominator) == 0;
            }
        }
        Py_DECREF(form);
        if (!ok) {
            if (!PyErr_Occurred())
                PyErr_SetString(PyExc_ValueError,
                                "forms are ('cross',), ('dot',), "
                                "('linear', w0, w1), ('cone', w0, w1, k)");
            goto cleanup;
        }
    }
    {
        spong_fence_policy policy = {(uint32_t)depth, 0};
        int status;
        /* Exact GMP work on decimal strings kept alive by owned[]. */
        Py_BEGIN_ALLOW_THREADS status = spong_fence_plan_arc_signs_decimal(
            self->plan, ra.num, ra.den, (size_t)ra.n, rb.num, rb.den,
            (size_t)rb.n, queries, (size_t)nq, &policy, signs);
        Py_END_ALLOW_THREADS
        if (status != SPONG_EXACT_OK) {
            fence_refused(status);
            goto cleanup;
        }
    }
    result = PyList_New(nq);
    if (result == NULL)
        goto cleanup;
    for (Py_ssize_t i = 0; i < nq; ++i) {
        fence_account(self, &signs[i]);
        PyObject *item = fence_sign_object(&signs[i]);
        if (item == NULL) {
            Py_CLEAR(result);
            goto cleanup;
        }
        PyList_SET_ITEM(result, i, item);
    }
cleanup:
    if (owned != NULL)
        for (size_t i = 0; i < 6 * slots; ++i)
            Py_XDECREF(owned[i]);
    PyMem_Free(owned);
    PyMem_Free(queries);
    PyMem_Free(signs);
    Py_XDECREF(fseq);
    fence_rationals_release(&ra);
    fence_rationals_release(&rb);
    return result;
}

/* launch_block(corners, s0, s1, kappa, c, b_lo, b_hi, max_pieces=6000,
 * max_depth=10): corners is eight binary64 values (a, b of corners 0..3). */
static PyObject *NativeFencePlan_launch_block(NativeFencePlan *self,
                                              PyObject *args) {
    PyObject *corners, *b_lo, *b_hi;
    spong_launch_block block;
    unsigned int max_pieces = 6000, depth = 10;
    if (!PyArg_ParseTuple(args, "OddddOO|II", &corners, &block.s[0], &block.s[1],
                          &block.kappa, &block.c, &b_lo, &b_hi, &max_pieces,
                          &depth))
        return NULL;
    if (self->plan == NULL) {
        PyErr_SetString(PyExc_ValueError, "fence plan is not initialised");
        return NULL;
    }
    PyObject *seq = PySequence_Fast(corners, "corners must be eight numbers");
    if (seq == NULL)
        return NULL;
    if (PySequence_Fast_GET_SIZE(seq) != 8) {
        Py_DECREF(seq);
        PyErr_SetString(PyExc_ValueError, "corners must be eight numbers");
        return NULL;
    }
    for (int i = 0; i < 8; ++i) {
        block.corner[i / 2][i % 2] =
            PyFloat_AsDouble(PySequence_Fast_GET_ITEM(seq, i));
        if (PyErr_Occurred()) {
            Py_DECREF(seq);
            return NULL;
        }
    }
    Py_DECREF(seq);
    PyObject *owned[4] = {NULL, NULL, NULL, NULL};
    const char *lo_num, *lo_den, *hi_num, *hi_den;
    PyObject *result = NULL;
    if (fence_rational_text(b_lo, owned, &lo_num, &lo_den) != 0 ||
        fence_rational_text(b_hi, owned + 2, &hi_num, &hi_den) != 0)
        goto cleanup;
    {
        spong_launch_policy policy = {(uint32_t)depth, (uint32_t)max_pieces, 0};
        spong_launch_verdict v;
        int status;
        Py_BEGIN_ALLOW_THREADS status = spong_fence_plan_launch_block(
            self->plan, &block, lo_num, lo_den, hi_num, hi_den, &policy, &v);
        Py_END_ALLOW_THREADS
        if (status != SPONG_EXACT_OK) {
            fence_refused(status);
            goto cleanup;
        }
        result = Py_BuildValue(
            "{s:i,s:O,s:(OO),s:(OO),s:O,s:I,s:d}", "orientation",
            (int)v.orientation, "saddle_inside",
            v.saddle_inside ? Py_True : Py_False, "side",
            v.side[0] ? Py_True : Py_False, v.side[1] ? Py_True : Py_False,
            "exit", v.exit[0] ? Py_True : Py_False,
            v.exit[1] ? Py_True : Py_False, "cone",
            v.cone ? Py_True : Py_False, "pieces", (unsigned int)v.pieces,
            "speed2_bound", v.speed2_bound);
    }
cleanup:
    for (int i = 0; i < 4; ++i)
        Py_XDECREF(owned[i]);
    return result;
}

/* fan_cell(kernel, C, right_a, right_b, left_a, left_b, level, order=6):
 * one fan cell proposed and tested in the backend.  Returns (outcome,
 * substeps, eps, (a, b) of the right end, (a, b) of the left end, grown,
 * tests); outcome 0 proved, 1 the stepper could not carry a wall, 2 no
 * refinement and angle passed. */
static PyObject *NativeFencePlan_fan_cell(NativeFencePlan *self, PyObject *args) {
    PyObject *kernel;
    double C, right[2], left[2], level;
    int order = 6;
    if (!PyArg_ParseTuple(args, "Odddddd|i", &kernel, &C, &right[0], &right[1],
                          &left[0], &left[1], &level, &order))
        return NULL;
    if (!PyObject_TypeCheck(kernel, &KernelType)) {
        PyErr_SetString(PyExc_TypeError, "fan_cell needs the model's Kernel");
        return NULL;
    }
    if (self->plan == NULL) {
        PyErr_SetString(PyExc_ValueError, "fence plan is not initialised");
        return NULL;
    }
    spong_field field = kernel_field((Kernel *)kernel);
    field.C = C;
    spong_fan_policy policy;
    spong_fan_policy_default(&policy);
    policy.order = order;
    spong_fan_cell cell;
    int status;
    Py_BEGIN_ALLOW_THREADS status = spong_fan_cell_propose(
        &field, self->plan, right, left, level, &policy, NULL, 0, &cell);
    Py_END_ALLOW_THREADS
    if (status != SPONG_EXACT_OK)
        return fence_refused(status);
    self->tests += cell.tests;
    return Py_BuildValue("(iId(dd)(dd)dI)", (int)cell.outcome,
                         (unsigned int)cell.substeps, cell.eps, cell.end[0][0],
                         cell.end[0][1], cell.end[1][0], cell.end[1][1],
                         cell.grown, (unsigned int)cell.tests);
}

/* graph_cell(kernel, C, v0a, v0b, v1a, v1b, chart, entry, points=None,
 * scale=0.0, width=None, max_depth=10): one cell of the graph chart, proposed
 * and decided in the backend.  chart 0 is x = a, 1 is x = b; entry 0
 * continues the exact half-width `width` (a Fraction), 1 takes the window
 * `points` ((a, b), (a, b)) across, 2 the edge `points`, 3 starts afresh
 * from the length `scale`.  Returns (False, tests), or (True, tests, upper,
 * lower, entry_gap, exit_gap, extended, (numerator, denominator)) with the
 * exact exit half-width. */
static PyObject *NativeFencePlan_graph_cell(NativeFencePlan *self, PyObject *args) {
    PyObject *kernel, *points = Py_None, *width_in = Py_None;
    double C, v0[2], v1[2], scale = 0.0, pts[4] = {0.0, 0.0, 0.0, 0.0};
    int chart, entry;
    unsigned int depth = 10;
    if (!PyArg_ParseTuple(args, "Odddddii|OdOI", &kernel, &C, &v0[0], &v0[1],
                          &v1[0], &v1[1], &chart, &entry, &points, &scale,
                          &width_in, &depth))
        return NULL;
    if (!PyObject_TypeCheck(kernel, &KernelType)) {
        PyErr_SetString(PyExc_TypeError, "graph_cell needs the model's Kernel");
        return NULL;
    }
    if (self->plan == NULL) {
        PyErr_SetString(PyExc_ValueError, "fence plan is not initialised");
        return NULL;
    }
    if (points != Py_None &&
        !PyArg_ParseTuple(points, "(dd)(dd)", &pts[0], &pts[1], &pts[2], &pts[3]))
        return NULL;
    spong_fence_width *width = NULL;
    int status = spong_fence_width_create(&width);
    if (status != SPONG_EXACT_OK)
        return fence_refused(status);
    if (width_in != Py_None) {
        PyObject *owned[2] = {NULL, NULL};
        const char *num = NULL, *den = NULL;
        int ok = fence_rational_text(width_in, owned, &num, &den) == 0;
        if (ok)
            status = spong_fence_width_set_decimal(width, num, den);
        Py_XDECREF(owned[0]);
        Py_XDECREF(owned[1]);
        if (!ok || status != SPONG_EXACT_OK) {
            spong_fence_width_destroy(width);
            return ok ? fence_refused(status) : NULL;
        }
    }
    spong_field field = kernel_field((Kernel *)kernel);
    field.C = C;
    spong_graph_cell cell;
    Py_BEGIN_ALLOW_THREADS status = spong_graph_cell_propose(
        &field, self->plan, v0, v1, chart, entry,
        points != Py_None ? pts : NULL, scale, width, depth, NULL, &cell);
    Py_END_ALLOW_THREADS
    PyObject *result = NULL;
    if (status != SPONG_EXACT_OK) {
        fence_refused(status);
    } else if (!cell.proved) {
        self->tests += cell.tests;
        result = Py_BuildValue("(OI)", Py_False, (unsigned int)cell.tests);
    } else {
        self->tests += cell.tests;
        char *num = NULL, *den = NULL;
        status = spong_fence_width_decimal(width, &num, &den);
        if (status != SPONG_EXACT_OK) {
            fence_refused(status);
        } else {
            PyObject *n = PyLong_FromString(num, NULL, 10);
            PyObject *d = PyLong_FromString(den, NULL, 10);
            if (n != NULL && d != NULL)
                result = Py_BuildValue(
                    "(OI(dd)(dd)ddO(OO))", Py_True, (unsigned int)cell.tests,
                    cell.upper[0], cell.upper[1], cell.lower[0], cell.lower[1],
                    cell.entry_gap, cell.exit_gap,
                    cell.extended ? Py_True : Py_False, n, d);
            Py_XDECREF(n);
            Py_XDECREF(d);
        }
        spong_fence_text_free(num);
        spong_fence_text_free(den);
    }
    spong_fence_width_destroy(width);
    return result;
}

/* ---------------------------------------------------------------- */
/* the ladder                                                        */
/* ---------------------------------------------------------------- */

typedef struct {
    PyObject_HEAD spong_ladder *ladder;
    PyObject *kernel;      /* owns the field's coefficient arrays */
    PyObject *plan;        /* owns the fence plan */
} NativeLadder;

static void NativeLadder_dealloc(NativeLadder *self) {
    spong_ladder_destroy(self->ladder);
    self->ladder = NULL;
    Py_XDECREF(self->kernel);
    Py_XDECREF(self->plan);
    Py_TYPE(self)->tp_free((PyObject *)self);
}

static PyObject *NativeLadder_advance(NativeLadder *self, PyObject *args) {
    unsigned int cells = 1;
    if (!PyArg_ParseTuple(args, "|I", &cells))
        return NULL;
    int32_t done = 0;
    int status;
    Py_BEGIN_ALLOW_THREADS status =
        spong_ladder_advance(self->ladder, (uint32_t)cells, &done);
    Py_END_ALLOW_THREADS
    if (status != SPONG_EXACT_OK)
        return fence_refused(status);
    return PyBool_FromLong(done);
}

static PyObject *NativeLadder_done(NativeLadder *self, void *closure) {
    (void)closure;
    spong_ladder_summary s;
    if (spong_ladder_summarize(self->ladder, &s) != SPONG_EXACT_OK)
        return fence_refused(SPONG_EXACT_INVALID_ARGUMENT);
    return PyBool_FromLong(s.done);
}

static PyObject *ladder_run_object(const spong_ladder_run *r) {
    return Py_BuildValue(
        "{s:I,s:I,s:I,s:I,s:d,s:d,s:d,s:d,s:d,s:I,s:d,s:{s:[dd],s:[dd]},s:d}",
        "first", (unsigned int)r->first, "cells", (unsigned int)r->cells,
        "fan", (unsigned int)r->fan, "graph", (unsigned int)r->graph,
        "max_eps", r->max_eps, "widening", r->widening, "length", r->length,
        "entry_gap", r->entry_gap, "top_level", r->top_level,
        "last", (unsigned int)r->last, "bottom_level", r->bottom_level,
        "exit", "right", r->exit[0][0], r->exit[0][1],
        "left", r->exit[1][0], r->exit[1][1], "exit_gap", r->exit_gap);
}

/* record(): the ladder so far, as scripts/fan_ladder.py reports it. */
static PyObject *NativeLadder_record(NativeLadder *self,
                                     PyObject *Py_UNUSED(ignored)) {
    static const double eps[7] = {1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2};
    static const char *const reasons[4] = {"", "carry", "test", "graph"};
    spong_ladder_summary s;
    if (spong_ladder_summarize(self->ladder, &s) != SPONG_EXACT_OK)
        return fence_refused(SPONG_EXACT_INVALID_ARGUMENT);
    if (s.too_short)
        return Py_BuildValue("{s:i,s:s}", "cells", 0, "note", "branch too short");
    PyObject *runs = PyList_New(0), *breaks = PyList_New(0), *hist = PyDict_New();
    PyObject *max_eps = NULL, *fraction = NULL, *inside = NULL, *first = NULL;
    PyObject *result = NULL;
    int ok = runs != NULL && breaks != NULL && hist != NULL;
    double largest = 0.0;
    for (uint32_t i = 0; ok && i < s.runs; ++i) {
        spong_ladder_run r;
        ok = spong_ladder_get_run(self->ladder, i, &r) == SPONG_EXACT_OK;
        if (!ok) {
            PyErr_SetString(PyExc_RuntimeError, "ladder run is not readable");
            break;
        }
        if (i == 0 || r.max_eps > largest)
            largest = r.max_eps;
        PyObject *item = ladder_run_object(&r);
        ok = item != NULL && PyList_Append(runs, item) == 0;
        Py_XDECREF(item);
    }
    for (uint32_t i = 0; ok && i < s.breaks; ++i) {
        spong_ladder_break b;
        ok = spong_ladder_get_break(self->ladder, i, &b) == SPONG_EXACT_OK;
        if (!ok) {
            PyErr_SetString(PyExc_RuntimeError, "ladder break is not readable");
            break;
        }
        PyObject *item = Py_BuildValue(
            "{s:I,s:s,s:s,s:d,s:d}", "cell", (unsigned int)b.cell, "reason",
            reasons[b.reason >= 1 && b.reason <= 3 ? b.reason : 0], "chart",
            b.chart == 1 ? "b" : "a", "a", b.a, "b", b.b);
        ok = item != NULL && PyList_Append(breaks, item) == 0;
        Py_XDECREF(item);
    }
    for (int i = 0; ok && i < 7; ++i) {
        if (s.eps_count[i] == 0)
            continue;
        PyObject *value = PyFloat_FromDouble(eps[i]);
        PyObject *key = value != NULL ? PyObject_Repr(value) : NULL;
        PyObject *count = PyLong_FromUnsignedLong(s.eps_count[i]);
        ok = key != NULL && count != NULL && PyDict_SetItem(hist, key, count) == 0;
        Py_XDECREF(value);
        Py_XDECREF(key);
        Py_XDECREF(count);
    }
    if (ok) {
        max_eps = s.runs ? PyFloat_FromDouble(largest) : Py_NewRef(Py_None);
        fraction = s.arclength != 0.0
            ? PyFloat_FromDouble(s.longest_run / s.arclength) : Py_NewRef(Py_None);
        inside = s.seen
            ? PyFloat_FromDouble((double)s.inside / (double)s.seen)
            : Py_NewRef(Py_None);
        first = s.first_cell == 0 ? Py_NewRef(Py_None)
            : PyUnicode_FromString(s.first_cell == 1 ? "fan" : "graph");
        ok = max_eps != NULL && fraction != NULL && inside != NULL && first != NULL;
    }
    if (ok)
        result = Py_BuildValue(
            "{s:d,s:d,s:I,s:I,s:I,s:I,s:I,s:O,s:O,s:I,s:O,s:O,s:d,s:d,s:O,s:O,"
            "s:K,s:O}",
            "top_level", s.top_level, "bottom_level", s.bottom_level,
            "cells", (unsigned int)s.cells, "proved", (unsigned int)s.proved,
            "fan_cells", (unsigned int)s.fan_cells,
            "graph_cells", (unsigned int)s.graph_cells,
            "handoffs", (unsigned int)s.handoffs, "runs", runs, "breaks", breaks,
            "collapse_cells", (unsigned int)s.collapse_cells, "eps_hist", hist,
            "max_eps", max_eps, "widening", s.widening, "arclength", s.arclength,
            "longest_run_fraction", fraction, "trace_inside", inside,
            "tests", (unsigned long long)s.tests, "first_cell", first);
    Py_XDECREF(runs);
    Py_XDECREF(breaks);
    Py_XDECREF(hist);
    Py_XDECREF(max_eps);
    Py_XDECREF(fraction);
    Py_XDECREF(inside);
    Py_XDECREF(first);
    return result;
}

static PyObject *ladder_rational(const char *const text[2]) {
    PyObject *n = PyLong_FromString(text[0], NULL, 10);
    PyObject *d = PyLong_FromString(text[1], NULL, 10);
    PyObject *pair = n != NULL && d != NULL ? PyTuple_Pack(2, n, d) : NULL;
    Py_XDECREF(n);
    Py_XDECREF(d);
    return pair;
}

static PyObject *ladder_arcs(const double *arc, uint32_t count) {
    PyObject *list = PyList_New((Py_ssize_t)count);
    for (uint32_t i = 0; list != NULL && i < count; ++i) {
        const double *a = arc + 8 * (size_t)i;
        PyObject *item = Py_BuildValue("(dddddddd)", a[0], a[1], a[2], a[3],
                                       a[4], a[5], a[6], a[7]);
        if (item == NULL)
            Py_CLEAR(list);
        else
            PyList_SET_ITEM(list, (Py_ssize_t)i, item);
    }
    return list;
}

/* pieces(): what the ladder accepted, in the order of the flow; see
 * spong_ladder_piece.  Doubles as floats, rationals as (numerator,
 * denominator) of ints, an arc as the 8-tuple (p0, m0, p1, m1). */
static PyObject *NativeLadder_pieces(NativeLadder *self,
                                     PyObject *Py_UNUSED(ignored)) {
    static const char *const origins[4] = {"seed", "walls", "fan", "graph"};
    static const char *const entries[4] = {"continue", "window", "edge", "fresh"};
    spong_ladder_summary s;
    if (spong_ladder_summarize(self->ladder, &s) != SPONG_EXACT_OK)
        return fence_refused(SPONG_EXACT_INVALID_ARGUMENT);
    PyObject *list = PyList_New(0);
    for (uint32_t i = 0; list != NULL && i < s.pieces; ++i) {
        spong_ladder_piece p;
        PyObject *item = NULL;
        if (spong_ladder_get_piece(self->ladder, i, &p) != SPONG_EXACT_OK ||
            p.origin < 0 || p.origin > 3) {
            PyErr_SetString(PyExc_RuntimeError, "ladder piece is not readable");
        } else if (p.kind == SPONG_PIECE_FAN) {
            PyObject *right = ladder_arcs(p.arc, p.arcs[0]);
            PyObject *left = ladder_arcs(
                p.arc != NULL ? p.arc + 8 * (size_t)p.arcs[0] : NULL, p.arcs[1]);
            static const char *const ties[3] = {"start", "same", "flip"};
            static const char *const leads[3] = {NULL, "right", "left"};
            PyObject *box = NULL;
            if (p.box_lateral == 0 || p.box_lateral == 1) {
                if (p.box_tie >= 0 && p.box_tie <= 2 && p.box_lead >= 0 &&
                    p.box_lead <= 2)
                    box = Py_BuildValue(
                        "{s:s,s:i,s:i,s:(dd),s:(dd),s:s,s:s}", "lateral",
                        p.box_lateral == 0 ? "a" : "b", "sign", (int)p.box_sign,
                        "other", (int)p.box_other, "lo", p.box_lo[0],
                        p.box_lo[1], "hi", p.box_hi[0], p.box_hi[1], "tie",
                        ties[p.box_tie], "lead", leads[p.box_lead]);
            } else {
                box = Py_NewRef(Py_None);
            }
            if (right != NULL && left != NULL && box != NULL)
                item = Py_BuildValue(
                    "{s:s,s:s,s:I,s:d,s:((dd)(dd)),s:((dd)(dd)),s:d,s:I,s:O,s:O,s:O}",
                    "kind", "fan", "origin", origins[p.origin],
                    "cell", (unsigned int)p.cell, "level", p.level,
                    "start", p.start[0][0], p.start[0][1], p.start[1][0],
                    p.start[1][1],
                    "end", p.end[0][0], p.end[0][1], p.end[1][0], p.end[1][1],
                    "eps", p.eps, "substeps", (unsigned int)p.substeps,
                    "right", right, "left", left, "box", box);

            Py_XDECREF(right);
            Py_XDECREF(left);
            Py_XDECREF(box);
        } else if (p.kind == SPONG_PIECE_GRAPH && p.entry >= 0 && p.entry <= 3) {
            const int windowed = p.entry == SPONG_GRAPH_WINDOW ||
                                 p.entry == SPONG_GRAPH_EDGE;
            PyObject *t_in = ladder_rational(p.t_in);
            PyObject *e_in = ladder_rational(p.e_in);
            PyObject *e_out = ladder_rational(p.e_out);
            PyObject *points = windowed
                ? Py_BuildValue("((dd)(dd))", p.point[0][0], p.point[0][1],
                                p.point[1][0], p.point[1][1])
                : Py_NewRef(Py_None);
            if (t_in != NULL && e_in != NULL && e_out != NULL && points != NULL)
                item = Py_BuildValue(
                    "{s:s,s:s,s:I,s:s,s:s,s:(dd),s:(dd),s:(dd),s:O,s:O,s:O,s:O,"
                    "s:(dd),s:(dd),s:O}",
                    "kind", "graph", "origin", origins[p.origin],
                    "cell", (unsigned int)p.cell, "chart", p.chart == 1 ? "b" : "a",
                    "entry", entries[p.entry], "v0", p.v0[0], p.v0[1],
                    "v1", p.v1[0], p.v1[1], "slope", p.slope[0], p.slope[1],
                    "t_in", t_in, "e_in", e_in, "e_out", e_out, "points", points,
                    "upper", p.upper[0], p.upper[1], "lower", p.lower[0],
                    p.lower[1], "extended", p.extended ? Py_True : Py_False);
            Py_XDECREF(t_in);
            Py_XDECREF(e_in);
            Py_XDECREF(e_out);
            Py_XDECREF(points);
        } else {
            PyErr_SetString(PyExc_RuntimeError, "ladder piece is not readable");
        }
        if (item != NULL) {
            /* no critical point in the piece: the interval of b that shows it */
            PyObject *fr = p.free
                ? Py_BuildValue("(dd)", p.free_b[0], p.free_b[1]) : Py_NewRef(Py_None);
            if (fr == NULL || PyDict_SetItemString(item, "free", fr) < 0)
                Py_CLEAR(item);
            Py_XDECREF(fr);
        }
        if (item != NULL && p.kind == SPONG_PIECE_FAN) {
            /* the chart in which the piece alone is proved with straight rungs */
            PyObject *st = (p.straight_lateral == 0 || p.straight_lateral == 1)
                ? Py_BuildValue("{s:s,s:i}", "lateral",
                                p.straight_lateral == 0 ? "a" : "b", "sign",
                                (int)p.straight_sign)
                : Py_NewRef(Py_None);
            if (st == NULL || PyDict_SetItemString(item, "straight", st) < 0)
                Py_CLEAR(item);
            Py_XDECREF(st);
        }
        if (item == NULL || PyList_Append(list, item) != 0)
            Py_CLEAR(list);
        Py_XDECREF(item);
    }
    return list;
}

static PyMethodDef NativeLadder_methods[] = {
    {"advance", (PyCFunction)NativeLadder_advance, METH_VARARGS,
     "advance(cells=1): attempt that many more cells; True when none remain."},
    {"record", (PyCFunction)NativeLadder_record, METH_NOARGS,
     "The ladder so far: counts, runs, breaks."},
    {"pieces", (PyCFunction)NativeLadder_pieces, METH_NOARGS,
     "What the ladder accepted, in the order of the flow: fan pieces (two "
     "walls of Hermite arcs) and graph pieces (h, t_in, e_in, e_out), "
     "enough to repeat every exact test."},
    {NULL, NULL, 0, NULL}};

static PyGetSetDef NativeLadder_getset[] = {
    {"done", (getter)NativeLadder_done, NULL,
     "True when every cell has been attempted.", NULL},
    {NULL, NULL, NULL, NULL, NULL}};

static PyTypeObject NativeLadderType = {
    PyVarObject_HEAD_INIT(NULL, 0).tp_name = "spong._native.Ladder",
    .tp_basicsize = sizeof(NativeLadder),
    .tp_dealloc = (destructor)NativeLadder_dealloc,
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "A ladder of proved cells along a traced branch "
              "(spong/spong_ladder.h); made by FencePlan.ladder.",
    .tp_methods = NativeLadder_methods,
    .tp_getset = NativeLadder_getset,
};

/* ladder(kernel, C, trace, skip, tail, max_cells, gap, order=6, walls=None):
 * a Ladder over the (n, 2) float64 trace; walls is ((a, b), (a, b)), the
 * right and left wall vertices a launch block hands on. */
static PyObject *NativeFencePlan_ladder(NativeFencePlan *self, PyObject *args) {
    PyObject *kernel, *trace, *walls = Py_None;
    double C, gap;
    unsigned int skip, tail, max_cells;
    int order = 6;
    if (!PyArg_ParseTuple(args, "OdOIIId|iO", &kernel, &C, &trace, &skip, &tail,
                          &max_cells, &gap, &order, &walls))
        return NULL;
    if (!PyObject_TypeCheck(kernel, &KernelType)) {
        PyErr_SetString(PyExc_TypeError, "ladder needs the model's Kernel");
        return NULL;
    }
    if (self->plan == NULL) {
        PyErr_SetString(PyExc_ValueError, "fence plan is not initialised");
        return NULL;
    }
    spong_ladder_options options;
    spong_ladder_options_default(&options);
    options.skip = (uint32_t)skip;
    options.tail = (uint32_t)tail;
    options.max_cells = (uint32_t)max_cells;
    options.gap = gap;
    options.fan.order = order;
    if (walls != Py_None) {
        if (!PyArg_ParseTuple(walls, "(dd)(dd)", &options.wall[0][0],
                              &options.wall[0][1], &options.wall[1][0],
                              &options.wall[1][1]))
            return NULL;
        options.has_walls = 1;
    }
    Py_buffer view;
    if (PyObject_GetBuffer(trace, &view,
                           PyBUF_FORMAT | PyBUF_ND | PyBUF_STRIDES) < 0)
        return NULL;
    if (view.ndim != 2 || view.shape == NULL || view.shape[1] != 2 ||
        view.itemsize != (Py_ssize_t)sizeof(double) || view.format == NULL ||
        strcmp(view.format, "d") != 0 || !PyBuffer_IsContiguous(&view, 'C')) {
        PyBuffer_Release(&view);
        PyErr_SetString(PyExc_ValueError,
                        "the trace must be a C-contiguous float64 array of "
                        "shape (n, 2)");
        return NULL;
    }
    NativeLadder *obj = PyObject_New(NativeLadder, &NativeLadderType);
    if (obj == NULL) {
        PyBuffer_Release(&view);
        return NULL;
    }
    obj->ladder = NULL;
    obj->kernel = Py_NewRef(kernel);
    obj->plan = Py_NewRef((PyObject *)self);
    spong_field field = kernel_field((Kernel *)kernel);
    field.C = C;
    int status = spong_ladder_create(&field, self->plan,
                                     (const double *)view.buf,
                                     (size_t)view.shape[0], &options,
                                     &obj->ladder);
    PyBuffer_Release(&view);
    if (status != SPONG_EXACT_OK) {
        Py_DECREF(obj);
        return fence_refused(status);
    }
    return (PyObject *)obj;
}

static PyObject *NativeFencePlan_stats(NativeFencePlan *self,
                                       PyObject *Py_UNUSED(ignored)) {
    return Py_BuildValue("{s:K,s:K,s:K,s:K}", "tests", self->tests, "pieces",
                         self->pieces, "unresolved", self->unresolved,
                         "peak_coefficient_bits", self->peak_bits);
}

static PyMethodDef NativeFencePlan_methods[] = {
    {"hermite", (PyCFunction)NativeFencePlan_hermite, METH_VARARGS,
     "hermite(p0a, p0b, m0a, m0b, p1a, p1b, m1a, m1b, max_depth=10): exact "
     "signs on [0, 1] of p' x F and p' . F along the cubic Hermite arc "
     "through the binary64 data; None where undecided at max_depth."},
    {"arc", (PyCFunction)NativeFencePlan_arc, METH_VARARGS,
     "arc(pa, pb, forms, max_depth=10): exact signs on [0, 1] of the forms "
     "along the arc with ascending rational coefficients pa, pb."},
    {"fan_cell", (PyCFunction)NativeFencePlan_fan_cell, METH_VARARGS,
     "fan_cell(kernel, C, right_a, right_b, left_a, left_b, level, order=6): "
     "one cell of an integration fan, proposed in binary64 and decided "
     "exactly; see spong/spong_ladder.h."},
    {"graph_cell", (PyCFunction)NativeFencePlan_graph_cell, METH_VARARGS,
     "graph_cell(kernel, C, v0a, v0b, v1a, v1b, chart, entry, points=None, "
     "scale=0.0, width=None, max_depth=10): one cell of the graph chart, "
     "proposed in binary64 and built and decided in rational arithmetic; "
     "see spong/spong_ladder.h."},
    {"ladder", (PyCFunction)NativeFencePlan_ladder, METH_VARARGS,
     "ladder(kernel, C, trace, skip, tail, max_cells, gap, order=6, "
     "walls=None): a Ladder over the trace; see spong/spong_ladder.h."},
    {"launch_block", (PyCFunction)NativeFencePlan_launch_block, METH_VARARGS,
     "launch_block(corners, s0, s1, kappa, c, b_lo, b_hi, max_pieces=6000, "
     "max_depth=10): the conditions of a launch block at a saddle, decided "
     "exactly in the order convex, saddle inside, edges, cone; evaluation "
     "stops at the first one not shown."},
    {"stats", (PyCFunction)NativeFencePlan_stats, METH_NOARGS,
     "Tests made through this plan, Bernstein pieces, unresolved tests, "
     "peak coefficient bits."},
    {NULL, NULL, 0, NULL}};

static PyTypeObject NativeFencePlanType = {
    PyVarObject_HEAD_INIT(NULL, 0).tp_name = "spong._native.FencePlan",
    .tp_basicsize = sizeof(NativeFencePlan),
    .tp_dealloc = (destructor)NativeFencePlan_dealloc,
    .tp_flags = Py_TPFLAGS_DEFAULT,
    .tp_doc = "Exact fence tests for the descent field of one model "
              "(A and B as integer numerators over one denominator each).",
    .tp_methods = NativeFencePlan_methods,
    .tp_init = (initproc)NativeFencePlan_init,
    .tp_new = PyType_GenericNew,
};

static PyObject *native_polynomial_sign_unit(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *coefficients;
    unsigned int depth = 10;
    if (!PyArg_ParseTuple(args, "O|I", &coefficients, &depth))
        return NULL;
    fence_rationals r;
    if (fence_rationals_from(coefficients, &r, "coefficients", 0) != 0)
        return NULL;
    spong_fence_policy policy = {(uint32_t)depth, 0};
    spong_fence_sign sign;
    int status;
    Py_BEGIN_ALLOW_THREADS status = spong_polynomial_sign_unit_decimal(
        r.num, r.den, (size_t)r.n, &policy, &sign);
    Py_END_ALLOW_THREADS
    fence_rationals_release(&r);
    if (status != SPONG_EXACT_OK)
        return fence_refused(status);
    return fence_sign_object(&sign);
}
