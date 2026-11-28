static PyObject *wall_bracket_object(const spong_wall_bracket_input *input) {
    spong_wall_bracket_result checked = {0};
    int status;
    Py_BEGIN_ALLOW_THREADS
    status = spong_wall_bracket_check(input, &checked);
    Py_END_ALLOW_THREADS

    PyObject *answer = NULL;
    if (status != 0) {
        PyErr_SetString(PyExc_ArithmeticError, checked.reason);
    } else {
        answer = Py_BuildValue("{s:[[ss][ss]],s:[[ss][ss]],s:[ss],s:[ss],s:{s:{s:l,s:l},s:{s:l,s:l}}}",
            "crossings_at_lower",
            checked.crossings[0][0][0], checked.crossings[0][0][1],
            checked.crossings[0][1][0], checked.crossings[0][1][1],
            "crossings_at_upper",
            checked.crossings[1][0][0], checked.crossings[1][0][1],
            checked.crossings[1][1][0], checked.crossings[1][1][1],
            "gap_at_lower", checked.gaps[0][0], checked.gaps[0][1],
            "gap_at_upper", checked.gaps[1][0], checked.gaps[1][1],
            "uniform_shot_bounds",
            "unstable", "state_derivative_upper", checked.state_derivative_upper[0],
            "parameter_forcing_upper", checked.parameter_forcing_upper[0],
            "stable", "state_derivative_upper", checked.state_derivative_upper[1],
            "parameter_forcing_upper", checked.parameter_forcing_upper[1]);
    }
    spong_wall_bracket_clear(&checked);
    return answer;
}

static PyObject *wall_shot_object(const spong_wall_shot_packet *shot) {
    PyObject *cells = PyList_New((Py_ssize_t)shot->cell_count);
    if (!cells)
        return NULL;
    const char *decimal = shot->cells;
    for (size_t i = 0; i < shot->cell_count; ++i) {
        PyObject *cell = PyTuple_New(SPONG_WALL_CELL_WIDTH);
        if (!cell) {
            Py_DECREF(cells);
            return NULL;
        }
        PyList_SET_ITEM(cells, (Py_ssize_t)i, cell);
        for (size_t j = 0; j < SPONG_WALL_CELL_WIDTH; ++j) {
            PyObject *value = PyLong_FromString(decimal, NULL, 10);
            if (!value) {
                Py_DECREF(cells);
                return NULL;
            }
            PyTuple_SET_ITEM(cell, (Py_ssize_t)j, value);
            decimal += strlen(decimal) + 1;
        }
    }
    return Py_BuildValue("{s:i,s:O,s:[ss],s:[ss],s:[ss],s:s,s:s,s:[ss],s:[ss],s:N}",
        "direction", shot->direction, "root_up", shot->root_up ? Py_True : Py_False,
        "saddle_a", shot->saddle_a[0], shot->saddle_a[1],
        "saddle_b", shot->saddle_b[0], shot->saddle_b[1],
        "slopes", shot->slopes[0], shot->slopes[1],
        "reach", shot->reach, "launch_b", shot->launch_b,
        "launch_box", shot->launch_box[0], shot->launch_box[1],
        "section_box", shot->section_box[0], shot->section_box[1],
        "cells", cells);
}

static PyObject *wall_proposals_object(const spong_wall_bracket_input *input, int uniform) {
    spong_wall_shot_result result = {0};
    int status;
    Py_BEGIN_ALLOW_THREADS
    status = uniform ? spong_wall_uniform_propose(input, &result)
                     : spong_wall_shot_propose(input, &result);
    Py_END_ALLOW_THREADS
    PyObject *shots = NULL;
    if (status != 0) {
        PyErr_SetString(PyExc_ArithmeticError, result.reason);
    } else {
        size_t count = uniform ? 2 : SPONG_WALL_SHOT_COUNT;
        shots = PyList_New((Py_ssize_t)count);
        if (shots) {
            for (size_t i = 0; i < count; ++i) {
                PyObject *shot = wall_shot_object(&result.shots[i]);
                if (!shot) {
                    Py_CLEAR(shots);
                    break;
                }
                PyList_SET_ITEM(shots, (Py_ssize_t)i, shot);
            }
        }
    }
    spong_wall_shot_clear(&result);
    return shots;
}

static PyObject *wall_shots_object(const spong_wall_bracket_input *input) {
    return wall_proposals_object(input, 0);
}

static PyObject *wall_uniform_object(const spong_wall_bracket_input *input) {
    return wall_proposals_object(input, 1);
}

static PyObject *wall_native_input(PyObject *args,
                                   PyObject *(*run)(const spong_wall_bracket_input *)) {
    PyObject *a, *b, *c, *saddles, *original, *refined;
    unsigned int reach_shift = 0, margin_shift = 0;
    const char *format = run == wall_uniform_object ? "OOOOOO|II" : "OOOOOO";
    if (!PyArg_ParseTuple(args, format, &a, &b, &c, &saddles, &original, &refined,
                          &reach_shift, &margin_shift))
        return NULL;
    RationalSequence alpha = {0}, beta = {0}, roots = {0}, outer = {0}, inner = {0};
    RationalText constant = {0};
    PyObject *answer = NULL;
    if (rational_sequence_from_object(a, &alpha, "alpha must be a sequence") ||
        rational_sequence_from_object(b, &beta, "beta must be a sequence") ||
        rational_text_from_object(c, &constant) ||
        rational_sequence_from_object(saddles, &roots, "saddle bounds must be a sequence") ||
        rational_sequence_from_object(original, &outer, "original bracket must be a sequence") ||
        rational_sequence_from_object(refined, &inner, "refined bracket must be a sequence"))
        goto done;
    if (roots.count != 4 || outer.count != 2 || inner.count != 2) {
        PyErr_SetString(PyExc_ValueError, "expected two saddle intervals and two parameter brackets");
        goto done;
    }
    spong_wall_bracket_input input = {
        .alpha = alpha.input, .beta = beta.input,
        .alpha_count = (size_t)alpha.count, .beta_count = (size_t)beta.count,
        .loss_constant = constant.input,
        .saddle_b = {{roots.input[0], roots.input[1]}, {roots.input[2], roots.input[3]}},
        .original = {outer.input[0], outer.input[1]}, .refined = {inner.input[0], inner.input[1]},
        .uniform_reach_shift = reach_shift, .uniform_slope_margin_shift = margin_shift,
    };
    answer = run(&input);

done:
    rational_text_clear(&constant);
    rational_sequence_clear(&alpha);
    rational_sequence_clear(&beta);
    rational_sequence_clear(&roots);
    rational_sequence_clear(&outer);
    rational_sequence_clear(&inner);
    return answer;
}

static PyObject *native_wall_bracket(PyObject *self, PyObject *args) {
    (void)self;
    return wall_native_input(args, wall_bracket_object);
}

static PyObject *native_wall_shot_packets(PyObject *self, PyObject *args) {
    (void)self;
    return wall_native_input(args, wall_shots_object);
}

static PyObject *native_wall_uniform_packets(PyObject *self, PyObject *args) {
    (void)self;
    return wall_native_input(args, wall_uniform_object);
}
