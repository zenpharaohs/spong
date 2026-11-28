
theory Pocket3_D10_Second_Original_Wall
  imports "Spong_Pocket3_D10_Second_Chart.Pocket3_D10_Second_Wall" "Spong_Residual_Replay.Wall_Similarity"
begin

definition g :: "real list" where "g = fold pmul [[(-1), 1], [(1/4), 1], [(1/16), 1], [(-1/64), 1], [(1/256), 1], [(1/1024), 1], [(-1/4096), 1], [(1/16384), 1], [(1/65536), 1], [(-1/262144), 1]] [1]"
definition moment :: "nat \<Rightarrow> real" where
  "moment n = 20 * (1 - (19 / 20)^(Suc n)) / real (Suc n)"
definition weight where
  "weight k P = map (\<lambda>(i,a). moment (i+k) * a) (zip [0..<length P] P)"
definition design_A where "design_A = weight 0 (pmul g g)"
definition design_B where "design_B = weight 1 g"
definition design_C where "design_C = moment 2"

definition h :: real where "h = (1/128)"
definition k :: real where "k = 288230376151711744"
definition ell :: real where "ell = (1/2251799813685248)"
definition section_b :: real where "section_b = (33/131072)"
abbreviation j :: real where "j \<equiv> k / (h * ell)"

interpretation original: model "smul Lambda design_A" design_B design_C for Lambda .

lemma chart_coefficients:
  "Pocket3_D10_Second_Wall_Uniform.A = smul (k^2 / ell) (pcomp design_A [section_b,h])"
  "Pocket3_D10_Second_Wall_Uniform.B = smul (k / ell) (pcomp design_B [section_b,h])"
  unfolding Pocket3_D10_Second_Wall_Uniform.A_def Pocket3_D10_Second_Wall_Uniform.B_def h_def
    k_def ell_def section_b_def design_A_def design_B_def weight_def g_def moment_def
  by eval+

lemma h_pos: "0 < h" and k_pos: "0 < k" and ell_pos: "0 < ell"
  by (simp_all add: h_def k_def ell_def frac_less_eq)

lemma similarity_coefficients:
  "wall_similarity_A j h h section_b (smul (k / h * p) design_A) =
    smul p Pocket3_D10_Second_Wall_Uniform.A"
  "wall_similarity_B j h h section_b design_B = Pocket3_D10_Second_Wall_Uniform.B"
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
     (\<forall>q\<in>{k / h * Pocket3_D10_Second_Wall_Uniform.L..k / h * Pocket3_D10_Second_Wall_Uniform.R}.
        signed_gap q = 0 \<longrightarrow> q = Lambda) \<and>
     original.orbit_on Lambda UNIV (\<lambda>r. fst (z r)) (\<lambda>r. snd (z r)) \<and>
     snd (z 0) = section_b \<and> (z \<longlongrightarrow> s) at_bot \<and> (z \<longlongrightarrow> t) at_top \<and>
     original.gradient_flow_field Lambda s = 0 \<and> original.gradient_flow_field Lambda t = 0 \<and>
     original.hessian_det Lambda (fst s) (snd s) < 0 \<and>
     original.hessian_det Lambda (fst t) (snd t) < 0 \<and>
     (12509/50000000) < snd s \<and> snd s < (25019/100000000) \<and>
     (388379/100000000) < snd t \<and> snd t < (19419/5000000)"
proof -
  obtain p D where p: "lower < p" "p < upper" "0 < D" "(shooting_gap has_real_derivative D) (at p)"
    "shooting_gap p = 0" and orbit:
    "model.wall_connecting_orbit (smul p Pocket3_D10_Second_Wall_Uniform.A) Pocket3_D10_Second_Wall_Uniform.B
      (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0)
      (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1) (crossing0 p)"
    and unique: "\<forall>q\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}.
      shooting_gap q = 0 \<longrightarrow> q = p"
    using pocket3_d10_second_wall_transverse by blast
  let ?Lambda = "k / h * p"
  let ?A = "smul ?Lambda design_A"
  let ?B = "design_B"
  let ?W = "wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0"
  let ?V = "wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1"
  let ?q = "crossing0 p"
  have jpos: "0 < j * h^2" using h_pos k_pos ell_pos by simp
  have square: "h^2 = h^2" by simp
  have ratio: "0 < k / h" "0 < h / k" using h_pos k_pos by simp_all
  have scaled: "k / h * lower < ?Lambda" "?Lambda < k / h * upper" "0 < h * D"
    by (rule mult_strict_left_mono[OF p(1) ratio(1)],
        rule mult_strict_left_mono[OF p(2) ratio(1)],
        rule mult_pos_pos[OF h_pos p(3)])
  have inverse: "h / k * (k / h * r) = r" "k / h * (h / k * r) = r" for r
    using h_pos k_pos by (simp_all add: field_simps)
  have gap: "signed_gap ?Lambda = 0"
    by (simp only: signed_gap_def inverse p(5) mult_zero_right)
  have uniq: "\<forall>q\<in>{k / h * Pocket3_D10_Second_Wall_Uniform.L..k / h * Pocket3_D10_Second_Wall_Uniform.R}.
      signed_gap q = 0 \<longrightarrow> q = ?Lambda"
  proof (intro ballI impI)
    fix q assume q: "q \<in> {k / h * Pocket3_D10_Second_Wall_Uniform.L..k / h * Pocket3_D10_Second_Wall_Uniform.R}"
      and zero: "signed_gap q = 0"
    from q have q0: "k / h * Pocket3_D10_Second_Wall_Uniform.L \<le> q"
      and q1: "q \<le> k / h * Pocket3_D10_Second_Wall_Uniform.R" by simp_all
    have "(h / k) * q \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}"
      using mult_left_mono[OF q0 less_imp_le[OF ratio(2)]]
        mult_left_mono[OF q1 less_imp_le[OF ratio(2)]]
      by (simp only: inverse atLeastAtMost_iff)
    moreover have "shooting_gap (h / k * q) = 0"
      using zero k_pos by (auto simp: signed_gap_def)
    ultimately have "h / k * q = p" using unique by blast
    then show "q = ?Lambda" by (metis inverse(2))
  qed
  let ?map = "\<lambda>s. (h * fst s, section_b + h * snd s)"
  have in_chart: "model.wall_connecting_orbit
      (wall_similarity_A j h h section_b ?A) (wall_similarity_B j h h section_b ?B) ?W ?V ?q"
    using orbit by (simp only: similarity_coefficients)
  from wall_similarity_connection[OF jpos square in_chart]
  obtain z s t where z: "snd (z 0) = section_b"
    "original.orbit_on ?Lambda UNIV (\<lambda>r. fst (z r)) (\<lambda>r. snd (z r))"
    "(z \<longlongrightarrow> ?map s) at_bot" "(z \<longlongrightarrow> ?map t) at_top"
    "original.gradient_flow_field ?Lambda (?map s) = 0"
    "original.gradient_flow_field ?Lambda (?map t) = 0"
    "original.hessian_det ?Lambda (fst (?map s)) (snd (?map s)) < 0"
    "original.hessian_det ?Lambda (fst (?map t)) (snd (?map t)) < 0"
    and s: "model.wall_saddle_in_launch (smul p Pocket3_D10_Second_Wall_Uniform.A) Pocket3_D10_Second_Wall_Uniform.B ?W s"
    and t: "model.wall_saddle_in_launch (wall_reverse_poly (smul p Pocket3_D10_Second_Wall_Uniform.A))
      (wall_reverse_poly Pocket3_D10_Second_Wall_Uniform.B) ?V (wall_reflect_point t)"
    unfolding similarity_coefficients comp_def by blast
  have bounds: "(12509/50000000) < section_b + h * fst (wl_y Pocket3_D10_Second_Wall_Uniform.launch0)"
    "section_b + h * snd (wl_y Pocket3_D10_Second_Wall_Uniform.launch0) < (25019/100000000)"
    "(388379/100000000) < section_b - h * snd (wl_y Pocket3_D10_Second_Wall_Uniform.launch1)"
    "section_b - h * fst (wl_y Pocket3_D10_Second_Wall_Uniform.launch1) < (19419/5000000)"
    unfolding section_b_def h_def Pocket3_D10_Second_Wall_Uniform.launch0_def Pocket3_D10_Second_Wall_Uniform.launch1_def
    by eval+
  have ys: "fst (wl_y Pocket3_D10_Second_Wall_Uniform.launch0) < snd s"
    "snd s < snd (wl_y Pocket3_D10_Second_Wall_Uniform.launch0)"
    using s by (auto simp: model.wall_saddle_in_launch_def wall_saddle_at_def)
  have yt: "fst (wl_y Pocket3_D10_Second_Wall_Uniform.launch1) < -snd t"
    "-snd t < snd (wl_y Pocket3_D10_Second_Wall_Uniform.launch1)"
    using t by (auto simp: model.wall_saddle_in_launch_def wall_saddle_at_def
        wall_reflect_point_def)
  have saddle_bounds: "(12509/50000000) < snd (?map s)" "snd (?map s) < (25019/100000000)"
    "(388379/100000000) < snd (?map t)" "snd (?map t) < (19419/5000000)"
  proof -
    show "(12509/50000000) < snd (?map s)"
      using bounds(1) mult_strict_left_mono[OF ys(1) h_pos]
      by (simp only: snd_conv; linarith)
    show "snd (?map s) < (25019/100000000)"
      using bounds(2) mult_strict_left_mono[OF ys(2) h_pos]
      by (simp only: snd_conv; linarith)
    show "(388379/100000000) < snd (?map t)"
      using bounds(3) mult_strict_left_mono[OF yt(2) h_pos]
      by (simp only: snd_conv mult_minus_right; linarith)
    show "snd (?map t) < (19419/5000000)"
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
  val _ = writeln "SPONG_POCKET3_D10_SECOND_WALL_CHECKED";
\<close>

end
