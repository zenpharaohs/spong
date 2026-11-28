"""Replay the transverse wall of Claude's pocket3-d10 design."""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
from types import SimpleNamespace

from spong import _native, _poly, model, sturm
from scripts.isabelle_replay import IsabelleSession, _poly as hol_poly, _rat, replay_environment
from scripts import replay_wall_shots, replay_wall_uniform

# The activation is monic with roots sign[i]/4**i.
SIGNS = (1, -1, -1, 1, -1, -1, 1, -1, -1, 1)


@dataclass(frozen=True)
class WallCase:
    section: Fraction
    h: Fraction
    k: int
    loss_scale: Fraction
    amplitude_sign: int
    saddles: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]
    # Both brackets use the chart parameter p = h/k*Lambda.
    wide: tuple[Fraction, Fraction]
    narrow: tuple[Fraction, Fraction]
    reach_shift: int
    margin_shift: int
    state_bound: int


CASES = {
    1: WallCase(
        section=Fraction(1, 32768), h=Fraction(1, 8192), k=2**83,
        loss_scale=Fraction(1, 32), amplitude_sign=-1,
        saddles=((Fraction("0.00000391"), Fraction("0.00000392")),
                 (Fraction("0.0000590"), Fraction("0.0000591"))),
        wide=(Fraction("3.4843985"), Fraction("3.4843987")),
        narrow=(Fraction("3.4843985958118658"), Fraction("3.4843985958118659")),
        reach_shift=24, margin_shift=16, state_bound=65536,
    ),
    2: WallCase(
        section=Fraction(33, 131072), h=Fraction(1, 128), k=2**58,
        loss_scale=Fraction(1, 2**51), amplitude_sign=1,
        saddles=((Fraction("0.00025018"), Fraction("0.00025019")),
                 (Fraction("0.00388379"), Fraction("0.00388380"))),
        wide=(Fraction("10.679338692"), Fraction("10.679338694")),
        narrow=(Fraction("10.67933869284676996"), Fraction("10.67933869284676999")),
        reach_shift=35, margin_shift=17, state_bound=2**24,
    ),
    3: WallCase(
        section=Fraction(17, 1024), h=Fraction(1, 2), k=2**18,
        loss_scale=Fraction(1, 2**67), amplitude_sign=-1,
        saddles=((Fraction("0.01600117"), Fraction("0.01600118")),
                 (Fraction("0.2246720"), Fraction("0.22467201"))),
        wide=(Fraction("9.733713640"), Fraction("9.733713646")),
        narrow=(Fraction("9.73371364306547726"), Fraction("9.73371364306547728")),
        reach_shift=30, margin_shift=17, state_bound=2**19,
    ),
}


def compose_affine(coefficients, section, scale):
    result = ()
    for coefficient in reversed(coefficients):
        result = _poly.add((coefficient,), _poly.mul((section, scale), result))
    return result


def proposal(case):
    g = (Fraction(1),)
    factors = []
    for i, sign in enumerate(SIGNS):
        factors.append((Fraction(-sign, 4**i), Fraction(1)))
        g = _poly.mul(g, factors[-1])
    moments = tuple(20 * (1 - Fraction(19, 20)**n) / n for n in range(1, 22))
    base = model.build((0, 1), g, moments)
    inventory = sturm.enumerate_critical_points(base)
    if not (inventory.psi_positive and inventory.morse):
        raise ArithmeticError("the degree-10 design requires a positive A and a Morse inventory")
    roots = []
    for source, (lo, hi) in zip(("B", "N"), case.saddles):
        saddle, = (p for p in inventory.saddles if p.source == source
                   and lo < p.interval.lo <= p.interval.hi < hi)
        root = sturm.refine(base.beta if source == "B" else base.N,
                            saddle.interval, Fraction(1, 10**66))
        roots.extend((edge - case.section) / case.h for edge in (root.lo, root.hi))
    # For x = Lambda*a, the chart uses x' = sign*x/k and b' = (b-section)/h.
    # With p = h/k*Lambda, its physical amplitude is a' = sign*a/h.
    chart = SimpleNamespace(
        alpha=_poly.scale(compose_affine(base.alpha, case.section, case.h),
                          case.k**2 / case.loss_scale),
        beta=_poly.scale(compose_affine(base.beta, case.section, case.h),
                         case.amplitude_sign * case.k / case.loss_scale),
        C=base.C / case.loss_scale,
    )
    # A short cone avoids dependency overestimates near the lower saddle.
    uniform = _native.wall_uniform_packets(chart.alpha, chart.beta, chart.C, roots,
                                           case.wide, case.narrow,
                                           case.reach_shift, case.margin_shift)
    narrow = replay_wall_shots.propose_packets(chart, roots, case.wide, case.narrow)
    return factors, chart, uniform, narrow


def original_theory(factors, case, wall, theory, marker):
    source_lo, source_hi = case.saddles[0]
    target_lo, target_hi = case.saddles[1]
    substitutions = {
        "@ACTIVATION@": "[" + ", ".join(map(hol_poly, factors)) + "]",
        "@h@": _rat(case.h), "@k@": _rat(case.k),
        "@l@": _rat(case.loss_scale), "@c@": _rat(case.section),
        "@a_scale@": "h" if case.amplitude_sign > 0 else "(-h)",
        "@signed_k@": "k" if case.amplitude_sign > 0 else "-k",
        "@source_lo@": _rat(source_lo), "@source_hi@": _rat(source_hi),
        "@target_lo@": _rat(target_lo), "@target_hi@": _rat(target_hi),
        "Pocket3_D10_Original_Wall": theory, "Pocket3_D10_Wall": wall,
        "pocket3_d10_wall_transverse": wall.lower() + "_transverse",
        "SPONG_POCKET3_D10_WALL_CHECKED": marker,
    }
    source = ORIGINAL_THEORY
    for old, new in substitutions.items():
        source = source.replace(old, new)
    return source


ORIGINAL_THEORY = r"""
theory Pocket3_D10_Original_Wall
  imports Pocket3_D10_Wall "Spong_Residual_Replay.Wall_Similarity"
begin

definition g :: "real list" where "g = fold pmul @ACTIVATION@ [1]"
definition moment :: "nat \<Rightarrow> real" where
  "moment n = 20 * (1 - (19 / 20)^(Suc n)) / real (Suc n)"
definition weight where
  "weight k P = map (\<lambda>(i,a). moment (i+k) * a) (zip [0..<length P] P)"
definition design_A where "design_A = weight 0 (pmul g g)"
definition design_B where "design_B = weight 1 g"
definition design_C where "design_C = moment 2"

definition h :: real where "h = @h@"
definition k :: real where "k = @k@"
definition ell :: real where "ell = @l@"
definition section_b :: real where "section_b = @c@"
abbreviation j :: real where "j \<equiv> k / (h * ell)"

interpretation original: model "smul Lambda design_A" design_B design_C for Lambda .

lemma chart_coefficients:
  "Pocket3_D10_Wall_Uniform.A = smul (k^2 / ell) (pcomp design_A [section_b,h])"
  "Pocket3_D10_Wall_Uniform.B = smul (@signed_k@ / ell) (pcomp design_B [section_b,h])"
  unfolding Pocket3_D10_Wall_Uniform.A_def Pocket3_D10_Wall_Uniform.B_def h_def
    k_def ell_def section_b_def design_A_def design_B_def weight_def g_def moment_def
  by eval+

lemma h_pos: "0 < h" and k_pos: "0 < k" and ell_pos: "0 < ell"
  by (simp_all add: h_def k_def ell_def frac_less_eq)

lemma similarity_coefficients:
  "wall_similarity_A j @a_scale@ h section_b (smul (k / h * p) design_A) =
    smul p Pocket3_D10_Wall_Uniform.A"
  "wall_similarity_B j @a_scale@ h section_b design_B = Pocket3_D10_Wall_Uniform.B"
  using h_pos k_pos ell_pos
  by (simp_all add: chart_coefficients wall_similarity_A_def wall_similarity_B_def
      pcomp_smul smul_smul_eq power2_eq_square field_simps algebra_simps)

definition signed_gap :: "real \<Rightarrow> real" where
  "signed_gap Lambda = k * shooting_gap (h / k * Lambda)"

lemma scaled_gap_derivative:
  assumes d: "(shooting_gap has_real_derivative D) (at p)"
  shows "(signed_gap has_real_derivative h * D) (at (k / h * p))"
proof -
  have d0: "((\<lambda>Lambda. h / k * Lambda) has_real_derivative h / k) (at (k / h * p))"
    using DERIV_cmult[OF DERIV_ident, of "h / k" "k / h * p"] by simp
  have at_p: "h / k * (k / h * p) = p" using h_pos k_pos by (simp add: field_simps)
  have d_at: "(shooting_gap has_real_derivative D) (at (h / k * (k / h * p)))"
    by (simp only: at_p d)
  note derivative = DERIV_cmult[OF DERIV_chain2[OF d_at d0], of k]
  have gap_fn: "signed_gap = (\<lambda>Lambda. k * shooting_gap (h / k * Lambda))"
    by (rule ext) (rule signed_gap_def)
  show ?thesis
    using derivative h_pos k_pos by (simp add: gap_fn field_simps)
qed

theorem degree10_wall_transverse:
  "\<exists>Lambda D z s t.
     k / h * lower < Lambda \<and> Lambda < k / h * upper \<and>
     signed_gap Lambda = 0 \<and> 0 < D \<and>
     (signed_gap has_real_derivative D) (at Lambda) \<and>
     (\<forall>q\<in>{k / h * Pocket3_D10_Wall_Uniform.L..k / h * Pocket3_D10_Wall_Uniform.R}.
        signed_gap q = 0 \<longrightarrow> q = Lambda) \<and>
     original.orbit_on Lambda UNIV (\<lambda>r. fst (z r)) (\<lambda>r. snd (z r)) \<and>
     snd (z 0) = section_b \<and> (z \<longlongrightarrow> s) at_bot \<and> (z \<longlongrightarrow> t) at_top \<and>
     original.gradient_flow_field Lambda s = 0 \<and> original.gradient_flow_field Lambda t = 0 \<and>
     original.hessian_det Lambda (fst s) (snd s) < 0 \<and>
     original.hessian_det Lambda (fst t) (snd t) < 0 \<and>
     @source_lo@ < snd s \<and> snd s < @source_hi@ \<and>
     @target_lo@ < snd t \<and> snd t < @target_hi@"
proof -
  obtain p D where p: "lower < p" "p < upper" "0 < D" "(shooting_gap has_real_derivative D) (at p)"
    "shooting_gap p = 0" and orbit:
    "model.wall_connecting_orbit (smul p Pocket3_D10_Wall_Uniform.A) Pocket3_D10_Wall_Uniform.B
      (wall_physical_launch p Pocket3_D10_Wall_Uniform.launch0)
      (wall_physical_launch p Pocket3_D10_Wall_Uniform.launch1) (crossing0 p)"
    and unique: "\<forall>q\<in>{Pocket3_D10_Wall_Uniform.L..Pocket3_D10_Wall_Uniform.R}.
      shooting_gap q = 0 \<longrightarrow> q = p"
    using pocket3_d10_wall_transverse by blast
  let ?Lambda = "k / h * p"
  let ?A = "smul ?Lambda design_A"
  let ?B = "design_B"
  let ?W = "wall_physical_launch p Pocket3_D10_Wall_Uniform.launch0"
  let ?V = "wall_physical_launch p Pocket3_D10_Wall_Uniform.launch1"
  let ?q = "crossing0 p"
  have jpos: "0 < j * @a_scale@^2" using h_pos k_pos ell_pos by simp
  have square: "h^2 = @a_scale@^2" by simp
  have ratio: "0 < k / h" "0 < h / k" using h_pos k_pos by simp_all
  have scaled: "k / h * lower < ?Lambda" "?Lambda < k / h * upper" "0 < h * D"
    by (rule mult_strict_left_mono[OF p(1) ratio(1)],
        rule mult_strict_left_mono[OF p(2) ratio(1)],
        rule mult_pos_pos[OF h_pos p(3)])
  have inverse: "h / k * (k / h * r) = r" "k / h * (h / k * r) = r" for r
    using h_pos k_pos by (simp_all add: field_simps)
  have gap: "signed_gap ?Lambda = 0"
    by (simp only: signed_gap_def inverse p(5) mult_zero_right)
  have uniq: "\<forall>q\<in>{k / h * Pocket3_D10_Wall_Uniform.L..k / h * Pocket3_D10_Wall_Uniform.R}.
      signed_gap q = 0 \<longrightarrow> q = ?Lambda"
  proof (intro ballI impI)
    fix q assume q: "q \<in> {k / h * Pocket3_D10_Wall_Uniform.L..k / h * Pocket3_D10_Wall_Uniform.R}"
      and zero: "signed_gap q = 0"
    from q have q0: "k / h * Pocket3_D10_Wall_Uniform.L \<le> q"
      and q1: "q \<le> k / h * Pocket3_D10_Wall_Uniform.R" by simp_all
    have "(h / k) * q \<in> {Pocket3_D10_Wall_Uniform.L..Pocket3_D10_Wall_Uniform.R}"
      using mult_left_mono[OF q0 less_imp_le[OF ratio(2)]]
        mult_left_mono[OF q1 less_imp_le[OF ratio(2)]]
      by (simp only: inverse atLeastAtMost_iff)
    moreover have "shooting_gap (h / k * q) = 0"
      using zero k_pos by (auto simp: signed_gap_def)
    ultimately have "h / k * q = p" using unique by blast
    then show "q = ?Lambda" by (metis inverse(2))
  qed
  let ?map = "\<lambda>s. (@a_scale@ * fst s, section_b + h * snd s)"
  have in_chart: "model.wall_connecting_orbit
      (wall_similarity_A j @a_scale@ h section_b ?A) (wall_similarity_B j @a_scale@ h section_b ?B) ?W ?V ?q"
    using orbit by (simp only: similarity_coefficients)
  from wall_similarity_connection[OF jpos square in_chart]
  obtain z s t where z: "snd (z 0) = section_b"
    "original.orbit_on ?Lambda UNIV (\<lambda>r. fst (z r)) (\<lambda>r. snd (z r))"
    "(z \<longlongrightarrow> ?map s) at_bot" "(z \<longlongrightarrow> ?map t) at_top"
    "original.gradient_flow_field ?Lambda (?map s) = 0"
    "original.gradient_flow_field ?Lambda (?map t) = 0"
    "original.hessian_det ?Lambda (fst (?map s)) (snd (?map s)) < 0"
    "original.hessian_det ?Lambda (fst (?map t)) (snd (?map t)) < 0"
    and s: "model.wall_saddle_in_launch (smul p Pocket3_D10_Wall_Uniform.A) Pocket3_D10_Wall_Uniform.B ?W s"
    and t: "model.wall_saddle_in_launch (wall_reverse_poly (smul p Pocket3_D10_Wall_Uniform.A))
      (wall_reverse_poly Pocket3_D10_Wall_Uniform.B) ?V (wall_reflect_point t)"
    unfolding similarity_coefficients comp_def by blast
  have bounds: "@source_lo@ < section_b + h * fst (wl_y Pocket3_D10_Wall_Uniform.launch0)"
    "section_b + h * snd (wl_y Pocket3_D10_Wall_Uniform.launch0) < @source_hi@"
    "@target_lo@ < section_b - h * snd (wl_y Pocket3_D10_Wall_Uniform.launch1)"
    "section_b - h * fst (wl_y Pocket3_D10_Wall_Uniform.launch1) < @target_hi@"
    unfolding section_b_def h_def Pocket3_D10_Wall_Uniform.launch0_def Pocket3_D10_Wall_Uniform.launch1_def
    by eval+
  have ys: "fst (wl_y Pocket3_D10_Wall_Uniform.launch0) < snd s"
    "snd s < snd (wl_y Pocket3_D10_Wall_Uniform.launch0)"
    using s by (auto simp: model.wall_saddle_in_launch_def wall_saddle_at_def)
  have yt: "fst (wl_y Pocket3_D10_Wall_Uniform.launch1) < -snd t"
    "-snd t < snd (wl_y Pocket3_D10_Wall_Uniform.launch1)"
    using t by (auto simp: model.wall_saddle_in_launch_def wall_saddle_at_def
        wall_reflect_point_def)
  have saddle_bounds: "@source_lo@ < snd (?map s)" "snd (?map s) < @source_hi@"
    "@target_lo@ < snd (?map t)" "snd (?map t) < @target_hi@"
  proof -
    show "@source_lo@ < snd (?map s)"
      using bounds(1) mult_strict_left_mono[OF ys(1) h_pos]
      by (simp only: snd_conv; linarith)
    show "snd (?map s) < @source_hi@"
      using bounds(2) mult_strict_left_mono[OF ys(2) h_pos]
      by (simp only: snd_conv; linarith)
    show "@target_lo@ < snd (?map t)"
      using bounds(3) mult_strict_left_mono[OF yt(2) h_pos]
      by (simp only: snd_conv mult_minus_right; linarith)
    show "snd (?map t) < @target_hi@"
      using bounds(4) mult_strict_left_mono[OF yt(1) h_pos]
      by (simp only: snd_conv mult_minus_right; linarith)
  qed
  show ?thesis using scaled gap scaled_gap_derivative[OF p(4)] uniq z saddle_bounds
    by (intro exI[of _ ?Lambda] exI[of _ "h * D"] exI[of _ z] exI[of _ "?map s"]
        exI[of _ "?map t"] conjI) assumption+
qed

ML \<open>
  val connection = @{thm degree10_wall_transverse};
  val _ = Thm.consolidate [connection];
  val _ = if Thm.nprems_of connection = 0 andalso null (Thm.hyps_of connection) then ()
    else error "Degree-10 wall theorem has undischarged hypotheses";
  val _ = writeln "SPONG_POCKET3_D10_WALL_CHECKED";
\<close>

end
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--connection", type=int, choices=sorted(CASES), default=1,
                        help="select the pocket3-d10 connection to replay")
    parser.add_argument("--write-theories", type=Path, help="write the proof packets to this directory")
    parser.add_argument("--prepare-only", action="store_true", help="generate the packets without invoking Isabelle")
    args = parser.parse_args()
    if args.prepare_only and args.write_theories is None:
        parser.error("--prepare-only requires --write-theories")
    start = perf_counter()
    case = CASES[args.connection]
    suffix = {1: "", 2: "_Second", 3: "_Third"}[args.connection]
    wall = f"Pocket3_D10{suffix}_Wall"
    theory = f"Pocket3_D10{suffix}_Original_Wall"
    marker = f"SPONG_POCKET3_D10{suffix.upper()}_WALL_CHECKED"
    factors, chart, uniform, narrow = proposal(case)
    payload = replay_wall_uniform.linked_theories(
        chart, uniform, narrow, original=case.wide, theory=wall,
        uniform_theory=wall + "_Uniform", endpoint_theory=wall + "_Shots",
        theorem_prefix=wall.lower(), state_bound=case.state_bound,
    )
    payload[f"{theory}.thy"] = original_theory(factors, case, wall, theory, marker)
    proposed = perf_counter()

    def write_and_check(directory):
        directory.mkdir(parents=True, exist_ok=True)
        for name, source in payload.items():
            (directory / name).write_text(source)
        if not args.prepare_only:
            executable, roots = replay_environment()
            session = IsabelleSession(executable, roots)
            try:
                session.check(str(directory.resolve()), theory, marker, timeout=1800)
            finally:
                session.close()

    if args.write_theories is None:
        with TemporaryDirectory(prefix="spong-pocket3-d10-wall-") as directory:
            write_and_check(Path(directory))
    else:
        write_and_check(args.write_theories)
    print(json.dumps({
        "isabelle": "not requested" if args.prepare_only else "accepted",
        "lambda_bracket": [str(p * case.k / case.h) for p in case.wide],
        "refined_lambda_bracket": [str(p * case.k / case.h) for p in case.narrow],
        "uniform_cells": [len(p["cells"]) for p in uniform],
        "endpoint_cells": [len(p["cells"]) for p in narrow],
        "proposal_seconds": proposed-start,
        "replay_seconds_with_session_start": perf_counter()-proposed,
    }, indent=2))


if __name__ == "__main__":
    main()
