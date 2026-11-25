#!/usr/bin/env python3
"""Export the first subdivided fence witness from a Spong branch certificate.

This experimental producer uses exact Python arithmetic with the same fence
polynomial as the native checker. The witness is verified independently in
Isabelle. A successful sign reported by the native checker alone is not a
witness.
"""
from fractions import Fraction
from math import comb, lcm
from pathlib import Path
from sys import argv

from spong import _poly as P


def compose(coeffs, arg):
    result = ()
    for coeff in reversed(coeffs):
        result = P.add((coeff,), P.mul(arg, result))
    return result


def hermite(x0, m0, x1, m1):
    delta = x1 - x0
    return (x0, m0, 3 * delta - 2 * m0 - m1, -2 * delta + m0 + m1)


def crossing(A, B, u, v, sign):
    ab, bb = compose(A, v), compose(B, v)
    fa = P.scale(P.sub(bb, P.mul(u, ab)), 2)
    fb = P.mul(u, P.sub(P.scale(compose(P.deriv(B), v), 2),
                         P.mul(u, compose(P.deriv(A), v))))
    return P.scale(P.sub(P.mul(P.deriv(u), fb), P.mul(P.deriv(v), fa)), sign)


def fences(path):
    numbers = iter(map(int, path.read_text().split()))

    def rational():
        return Fraction(next(numbers), next(numbers))

    def dyadic():
        return Fraction(next(numbers)) * Fraction(2) ** next(numbers)

    A = tuple(rational() for _ in range(next(numbers)))
    B = tuple(rational() for _ in range(next(numbers)))
    rational()  # C is absent from the field.
    for run in range(next(numbers)):
        lateral_a, positive = next(numbers), next(numbers)
        right_sign = (1 if positive else -1) * (-1 if lateral_a else 1)
        for piece in range(next(numbers)):
            for _ in range(4):
                dyadic()
            for side, sign in (("right", right_sign), ("left", -right_sign)):
                for index in range(next(numbers)):
                    a0, b0, ma0, mb0, a1, b1, ma1, mb1 = (dyadic() for _ in range(8))
                    u, v = hermite(a0, ma0, a1, ma1), hermite(b0, mb0, b1, mb1)
                    yield (run, piece, side, index), A, B, u, v, sign


def witness(coeffs, depth=10):
    n = len(coeffs) - 1
    bernstein = [
        sum(coeffs[i] * comb(n - i, j - i) for i in range(j + 1))
        for j in range(n, -1, -1)
    ]
    if all(c > 0 for c in bernstein):
        return bernstein
    if depth == 0 or bernstein[0] <= 0 or bernstein[-1] <= 0:
        return None
    half = [c << (len(coeffs) - i) for i, c in enumerate(coeffs)]
    shifted = [
        sum(half[j] * comb(j, i) for j in range(i, n + 1))
        for i in range(n + 1)
    ]
    left, right = witness(half, depth - 1), witness(shifted, depth - 1)
    return (left, right) if left is not None and right is not None else None


def integer_scale(coeffs):
    denominator = lcm(*(c.denominator for c in coeffs))
    return denominator, [int(denominator * c) for c in coeffs]


def choose(path):
    first = None
    for location, A, B, u, v, sign in fences(path):
        p = crossing(A, B, u, v, sign)
        d, cs = integer_scale(p)
        tree = witness(cs)
        if tree is None:
            continue
        data = location, A, B, u, v, sign, d, cs, tree
        if isinstance(tree, tuple):
            return data
        if first is None:
            first = data
    if first is None:
        raise ValueError("no positive fence found")
    return first


def proof_text(data):
    location, A, B, u, v, sign, scale, coeffs, tree = data
    run, piece, side, index = location

    def numbers(values):
        return "[" + ",\n      ".join(str(c) for c in values) + "]"

    def scaled(values):
        denominator, integers = integer_scale(values)
        return f"({denominator}, {numbers(integers)})"

    def proof_tree(node):
        if isinstance(node, list):
            return f"Sign_Leaf {numbers(node)}"
        return f"Sign_Split ({proof_tree(node[0])}) ({proof_tree(node[1])})"

    return rf'''theory Quartet_Fence_Witness
  imports Scaled_Fence "HOL-Library.Code_Target_Numeral"
begin

text \<open>Minimal-quartet branch 4, run {run}, piece {piece}, {side} arc {index}, indexed from zero.\<close>

type_synonym fence_integer_inputs =
  "scaled_poly \<times> scaled_poly \<times> scaled_poly \<times> scaled_poly \<times> int"

definition fence_scaled_inputs :: fence_integer_inputs where
  "fence_scaled_inputs = ({scaled(A)}, {scaled(B)}, {scaled(u)}, {scaled(v)}, {sign})"

definition fence_inputs :: "real list \<times> real list \<times> real list \<times> real list \<times> real" where
  "fence_inputs = (case fence_scaled_inputs of (A,B,u,v,k) \<Rightarrow>
    (scaled_decode A, scaled_decode B, scaled_decode u, scaled_decode v, real_of_int k))"

definition fence_polynomial :: "real list \<times> real list \<times> real list \<times> real list \<times> real \<Rightarrow> real list" where
  "fence_polynomial input = (case input of (A,B,u,v,k) \<Rightarrow> smul k (crs_p A B u v))"

definition fence_scale :: int where
  "fence_scale = {scale}"

definition fence_integers :: "int list" where
  "fence_integers = {numbers(coeffs)}"

definition fence_witness :: sign_tree where
  "fence_witness = {proof_tree(tree)}"

lemma original_check: "pos01 10 (fence_polynomial fence_inputs)"
  by eval

lemma witness_binding: "sign_binding (fence_polynomial fence_inputs) fence_scale fence_integers"
  by eval

definition integer_binding_check :: "fence_integer_inputs \<Rightarrow> bool" where
  "integer_binding_check input = (case input of (A,B,u,v,k) \<Rightarrow>
    cross_witness_binding A B u v k fence_scale fence_integers)"

lemma integer_witness_binding: "integer_binding_check fence_scaled_inputs"
  by eval

lemma witness_replay: "sign_replay fence_integers fence_witness"
  by eval

lemma rejects_wrong_polynomial:
  "\<not> sign_binding (psub (fence_polynomial fence_inputs) [1]) fence_scale fence_integers"
  by eval

lemma rejects_wrong_leaf: "\<not> sign_replay fence_integers (Sign_Leaf [1])"
  by eval

lemma rejects_reversed_field:
  "(case fence_scaled_inputs of (A,B,u,v,k) \<Rightarrow> \<not> integer_binding_check (A,B,u,v,-k))"
  by eval

lemma rejects_changed_integer_coefficient:
  "(case fence_scaled_inputs of (A,B,u,v,k) \<Rightarrow>
    \<not> cross_witness_binding A B u v k fence_scale
      ((hd fence_integers + 1) # tl fence_integers))"
  by eval

lemma rejects_zero_denominator:
  "(case fence_scaled_inputs of (A,B,u,v,k) \<Rightarrow>
    \<not> integer_binding_check ((0, snd A),B,u,v,k))"
  by eval

theorem quartet_fence_sign:
  assumes "0 \<le> t" "t \<le> 1"
  shows "0 < pev (fence_polynomial fence_inputs) t"
proof -
  obtain A B u v k where inputs: "fence_scaled_inputs = (A,B,u,v,k)"
    by (cases fence_scaled_inputs) blast
  have "cross_witness_binding A B u v k fence_scale fence_integers"
    using integer_witness_binding by (simp add: integer_binding_check_def inputs)
  from cross_witness_sound[OF this witness_replay assms] show ?thesis
    by (simp add: fence_polynomial_def fence_inputs_def inputs)
qed

definition baseline_check where
  "baseline_check input = pos01 10 (fence_polynomial input)"

definition binding_check where
  "binding_check input = sign_binding (fence_polynomial input) fence_scale fence_integers"

ML \<open>
  local
    val input = @{{code fence_inputs}};
    val integer_input = @{{code fence_scaled_inputs}};
    val integers = @{{code fence_integers}};
    val witness = @{{code fence_witness}};
    fun measure trials label check =
      let
        val _ = if check () then () else error (label ^ " rejected the fixture");
        val (timing, ()) = Timing.timing
          (fn () => funpow trials (fn () => if check () then () else error label) ()) ();
      in writeln (label ^ " (" ^ string_of_int trials ^ "): " ^ Timing.message timing) end;
  in
    val _ = measure 100 "Original sign check" (fn () => @{{code baseline_check}} input);
    val _ = measure 100 "Rational witness binding" (fn () => @{{code binding_check}} input);
    val _ = measure 10000 "Integer witness binding"
      (fn () => @{{code integer_binding_check}} integer_input);
    val _ = measure 10000 "Witness replay" (fn () => @{{code sign_replay}} integers witness);
  end;
\<close>

end
'''


if __name__ == "__main__":
    if len(argv) != 2:
        raise SystemExit("usage: fence_witness.py BRANCH_CERTIFICATE")
    data = choose(Path(argv[1]))
    print(proof_text(data), end="")
