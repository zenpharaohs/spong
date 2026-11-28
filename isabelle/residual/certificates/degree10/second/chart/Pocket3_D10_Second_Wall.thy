theory Pocket3_D10_Second_Wall
  imports "Spong_Residual_Replay.Wall_Connection" "Pocket3_D10_Second_Wall_Uniform" "Pocket3_D10_Second_Wall_Shots"
begin
lemma endpoint_fields0: "Pocket3_D10_Second_Wall_Shots.A0 = (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A0)" "Pocket3_D10_Second_Wall_Shots.B0 = Pocket3_D10_Second_Wall_Uniform.B0"
  by (simp_all add: Pocket3_D10_Second_Wall_Shots.A0_def Pocket3_D10_Second_Wall_Shots.B0_def Pocket3_D10_Second_Wall_Uniform.A0_def Pocket3_D10_Second_Wall_Uniform.B0_def    Pocket3_D10_Second_Wall_Shots.base_A_def Pocket3_D10_Second_Wall_Shots.base_B_def Pocket3_D10_Second_Wall_Uniform.A_def Pocket3_D10_Second_Wall_Uniform.B_def smul_smul_eq)
lemma endpoint_link_checks0:
  "wall_unique_critical_ok (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0 (wl_y (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0))"
  "wl_y (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0) = wl_y Pocket3_D10_Second_Wall_Shots.launch0"
  "fst (wl_slopes (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)) \<le> fst (wl_slopes Pocket3_D10_Second_Wall_Shots.launch0)"
  "snd (wl_slopes Pocket3_D10_Second_Wall_Shots.launch0) \<le> snd (wl_slopes (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0))"
  "fst (wl_rung (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)) - fst (wl_y (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)) \<le> wl_reach (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)"
  "wall_contracting_launch_ok (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0 (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)"
  "fst (wall_physical_rung (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.section0) = fst Pocket3_D10_Second_Wall_Shots.section0"
  by eval+
lemma endpoint_identity0:
  assumes "model.wall_shot_at (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0 (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_rung (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.section0) x" "model.wall_shot_at Pocket3_D10_Second_Wall_Shots.A0 Pocket3_D10_Second_Wall_Shots.B0 Pocket3_D10_Second_Wall_Shots.launch0 Pocket3_D10_Second_Wall_Shots.section0 y"
  shows "x = y"
  using assms(2)[unfolded endpoint_fields0]
  by (rule model.wall_shots_same_branch[OF assms(1) _ endpoint_link_checks0])
lemma endpoint_fields1: "Pocket3_D10_Second_Wall_Shots.A1 = (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A1)" "Pocket3_D10_Second_Wall_Shots.B1 = Pocket3_D10_Second_Wall_Uniform.B1"
  by (simp_all add: Pocket3_D10_Second_Wall_Shots.A1_def Pocket3_D10_Second_Wall_Shots.B1_def Pocket3_D10_Second_Wall_Uniform.A1_def Pocket3_D10_Second_Wall_Uniform.B1_def    Pocket3_D10_Second_Wall_Shots.base_A_def Pocket3_D10_Second_Wall_Shots.base_B_def Pocket3_D10_Second_Wall_Uniform.A_def Pocket3_D10_Second_Wall_Uniform.B_def smul_smul_eq)
lemma endpoint_link_checks1:
  "wall_unique_critical_ok (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1 (wl_y (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1))"
  "wl_y (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1) = wl_y Pocket3_D10_Second_Wall_Shots.launch1"
  "fst (wl_slopes (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)) \<le> fst (wl_slopes Pocket3_D10_Second_Wall_Shots.launch1)"
  "snd (wl_slopes Pocket3_D10_Second_Wall_Shots.launch1) \<le> snd (wl_slopes (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1))"
  "fst (wl_rung (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)) - fst (wl_y (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)) \<le> wl_reach (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)"
  "wall_contracting_launch_ok (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1 (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)"
  "fst (wall_physical_rung (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.section1) = fst Pocket3_D10_Second_Wall_Shots.section1"
  by eval+
lemma endpoint_identity1:
  assumes "model.wall_shot_at (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1 (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1) (wall_physical_rung (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.section1) x" "model.wall_shot_at Pocket3_D10_Second_Wall_Shots.A1 Pocket3_D10_Second_Wall_Shots.B1 Pocket3_D10_Second_Wall_Shots.launch1 Pocket3_D10_Second_Wall_Shots.section1 y"
  shows "x = y"
  using assms(2)[unfolded endpoint_fields1]
  by (rule model.wall_shots_same_branch[OF assms(1) _ endpoint_link_checks1])
lemma endpoint_fields2: "Pocket3_D10_Second_Wall_Shots.A2 = (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A0)" "Pocket3_D10_Second_Wall_Shots.B2 = Pocket3_D10_Second_Wall_Uniform.B0"
  by (simp_all add: Pocket3_D10_Second_Wall_Shots.A2_def Pocket3_D10_Second_Wall_Shots.B2_def Pocket3_D10_Second_Wall_Uniform.A0_def Pocket3_D10_Second_Wall_Uniform.B0_def    Pocket3_D10_Second_Wall_Shots.base_A_def Pocket3_D10_Second_Wall_Shots.base_B_def Pocket3_D10_Second_Wall_Uniform.A_def Pocket3_D10_Second_Wall_Uniform.B_def smul_smul_eq)
lemma endpoint_link_checks2:
  "wall_unique_critical_ok (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0 (wl_y (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0))"
  "wl_y (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0) = wl_y Pocket3_D10_Second_Wall_Shots.launch2"
  "fst (wl_slopes (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)) \<le> fst (wl_slopes Pocket3_D10_Second_Wall_Shots.launch2)"
  "snd (wl_slopes Pocket3_D10_Second_Wall_Shots.launch2) \<le> snd (wl_slopes (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0))"
  "fst (wl_rung (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)) - fst (wl_y (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)) \<le> wl_reach (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)"
  "wall_contracting_launch_ok (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0 (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0)"
  "fst (wall_physical_rung (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.section0) = fst Pocket3_D10_Second_Wall_Shots.section2"
  by eval+
lemma endpoint_identity2:
  assumes "model.wall_shot_at (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0 (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_rung (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.section0) x" "model.wall_shot_at Pocket3_D10_Second_Wall_Shots.A2 Pocket3_D10_Second_Wall_Shots.B2 Pocket3_D10_Second_Wall_Shots.launch2 Pocket3_D10_Second_Wall_Shots.section2 y"
  shows "x = y"
  using assms(2)[unfolded endpoint_fields2]
  by (rule model.wall_shots_same_branch[OF assms(1) _ endpoint_link_checks2])
lemma endpoint_fields3: "Pocket3_D10_Second_Wall_Shots.A3 = (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A1)" "Pocket3_D10_Second_Wall_Shots.B3 = Pocket3_D10_Second_Wall_Uniform.B1"
  by (simp_all add: Pocket3_D10_Second_Wall_Shots.A3_def Pocket3_D10_Second_Wall_Shots.B3_def Pocket3_D10_Second_Wall_Uniform.A1_def Pocket3_D10_Second_Wall_Uniform.B1_def    Pocket3_D10_Second_Wall_Shots.base_A_def Pocket3_D10_Second_Wall_Shots.base_B_def Pocket3_D10_Second_Wall_Uniform.A_def Pocket3_D10_Second_Wall_Uniform.B_def smul_smul_eq)
lemma endpoint_link_checks3:
  "wall_unique_critical_ok (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1 (wl_y (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1))"
  "wl_y (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1) = wl_y Pocket3_D10_Second_Wall_Shots.launch3"
  "fst (wl_slopes (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)) \<le> fst (wl_slopes Pocket3_D10_Second_Wall_Shots.launch3)"
  "snd (wl_slopes Pocket3_D10_Second_Wall_Shots.launch3) \<le> snd (wl_slopes (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1))"
  "fst (wl_rung (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)) - fst (wl_y (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)) \<le> wl_reach (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)"
  "wall_contracting_launch_ok (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1 (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1)"
  "fst (wall_physical_rung (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.section1) = fst Pocket3_D10_Second_Wall_Shots.section3"
  by eval+
lemma endpoint_identity3:
  assumes "model.wall_shot_at (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1 (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1) (wall_physical_rung (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.section1) x" "model.wall_shot_at Pocket3_D10_Second_Wall_Shots.A3 Pocket3_D10_Second_Wall_Shots.B3 Pocket3_D10_Second_Wall_Shots.launch3 Pocket3_D10_Second_Wall_Shots.section3 y"
  shows "x = y"
  using assms(2)[unfolded endpoint_fields3]
  by (rule model.wall_shots_same_branch[OF assms(1) _ endpoint_link_checks3])
theorem uniform_endpoint_signs:
  assumes "model.wall_shot_at (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0 (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_rung (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.section0) q0"
    and "model.wall_shot_at (smul (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1 (wall_physical_launch (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1) (wall_physical_rung (266983467321169249/25000000000000000) Pocket3_D10_Second_Wall_Uniform.section1) q1"
    and "model.wall_shot_at (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0 (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_rung (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.section0) q2"
    and "model.wall_shot_at (smul (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1 (wall_physical_launch (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.launch1) (wall_physical_rung (1067933869284676999/100000000000000000) Pocket3_D10_Second_Wall_Uniform.section1) q3"
  shows "fst q0 < fst q1" "fst q3 < fst q2"
proof -
  from Pocket3_D10_Second_Wall_Shots.lower_shots_separated obtain s0 s1 where
    s: "model.wall_shot_at Pocket3_D10_Second_Wall_Shots.A0 Pocket3_D10_Second_Wall_Shots.B0 Pocket3_D10_Second_Wall_Shots.launch0 Pocket3_D10_Second_Wall_Shots.section0 s0"
       "model.wall_shot_at Pocket3_D10_Second_Wall_Shots.A1 Pocket3_D10_Second_Wall_Shots.B1 Pocket3_D10_Second_Wall_Shots.launch1 Pocket3_D10_Second_Wall_Shots.section1 s1" "fst s0 < fst s1" by blast
  with endpoint_identity0[OF assms(1) s(1)] endpoint_identity1[OF assms(2) s(2)]
  show "fst q0 < fst q1" by simp
  from Pocket3_D10_Second_Wall_Shots.upper_shots_separated obtain s3 s2 where
    s: "model.wall_shot_at Pocket3_D10_Second_Wall_Shots.A3 Pocket3_D10_Second_Wall_Shots.B3 Pocket3_D10_Second_Wall_Shots.launch3 Pocket3_D10_Second_Wall_Shots.section3 s3"
       "model.wall_shot_at Pocket3_D10_Second_Wall_Shots.A2 Pocket3_D10_Second_Wall_Shots.B2 Pocket3_D10_Second_Wall_Shots.launch2 Pocket3_D10_Second_Wall_Shots.section2 s2" "fst s3 < fst s2" by blast
  with endpoint_identity3[OF assms(4) s(1)] endpoint_identity2[OF assms(3) s(2)]
  show "fst q3 < fst q2" by simp
qed
definition crossing0 :: "real \<Rightarrow> real \<times> real" where
  "crossing0 = (SOME q. (\<forall>p\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. model.wall_shot_at (smul p Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0
    (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_rung p Pocket3_D10_Second_Wall_Uniform.section0) (q p))
    \<and> continuous_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. p * fst (q p))
    \<and> strict_mono_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. (1) * (p * fst (q p)))
    \<and> (\<forall>v\<in>{Pocket3_D10_Second_Wall_Uniform.L<..<Pocket3_D10_Second_Wall_Uniform.R}. \<exists>D>0. ((\<lambda>p. (1) * (p * fst (q p)))
      has_real_derivative D) (at v)))"
lemma crossing_spec0:
  "(\<forall>p\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. model.wall_shot_at (smul p Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0
    (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_rung p Pocket3_D10_Second_Wall_Uniform.section0) (crossing0 p))
    \<and> continuous_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. p * fst (crossing0 p))
    \<and> strict_mono_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. (1) * (p * fst (crossing0 p)))
    \<and> (\<forall>v\<in>{Pocket3_D10_Second_Wall_Uniform.L<..<Pocket3_D10_Second_Wall_Uniform.R}. \<exists>D>0. ((\<lambda>p. (1) * (p * fst (crossing0 p)))
      has_real_derivative D) (at v))"
  unfolding crossing0_def by (rule someI_ex[OF Pocket3_D10_Second_Wall_Uniform.family0])
lemma crossing_shot0:
  assumes "p \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}"
  shows "model.wall_shot_at (smul p Pocket3_D10_Second_Wall_Uniform.A0) Pocket3_D10_Second_Wall_Uniform.B0
    (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_rung p Pocket3_D10_Second_Wall_Uniform.section0) (crossing0 p)"
  using crossing_spec0 assms by blast
definition crossing1 :: "real \<Rightarrow> real \<times> real" where
  "crossing1 = (SOME q. (\<forall>p\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. model.wall_shot_at (smul p Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1
    (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1) (wall_physical_rung p Pocket3_D10_Second_Wall_Uniform.section1) (q p))
    \<and> continuous_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. p * fst (q p))
    \<and> strict_mono_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. (-1) * (p * fst (q p)))
    \<and> (\<forall>v\<in>{Pocket3_D10_Second_Wall_Uniform.L<..<Pocket3_D10_Second_Wall_Uniform.R}. \<exists>D>0. ((\<lambda>p. (-1) * (p * fst (q p)))
      has_real_derivative D) (at v)))"
lemma crossing_spec1:
  "(\<forall>p\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. model.wall_shot_at (smul p Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1
    (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1) (wall_physical_rung p Pocket3_D10_Second_Wall_Uniform.section1) (crossing1 p))
    \<and> continuous_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. p * fst (crossing1 p))
    \<and> strict_mono_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. (-1) * (p * fst (crossing1 p)))
    \<and> (\<forall>v\<in>{Pocket3_D10_Second_Wall_Uniform.L<..<Pocket3_D10_Second_Wall_Uniform.R}. \<exists>D>0. ((\<lambda>p. (-1) * (p * fst (crossing1 p)))
      has_real_derivative D) (at v))"
  unfolding crossing1_def by (rule someI_ex[OF Pocket3_D10_Second_Wall_Uniform.family1])
lemma crossing_shot1:
  assumes "p \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}"
  shows "model.wall_shot_at (smul p Pocket3_D10_Second_Wall_Uniform.A1) Pocket3_D10_Second_Wall_Uniform.B1
    (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1) (wall_physical_rung p Pocket3_D10_Second_Wall_Uniform.section1) (crossing1 p)"
  using crossing_spec1 assms by blast
definition lower :: real where "lower = (266983467321169249/25000000000000000)"
definition upper :: real where "upper = (1067933869284676999/100000000000000000)"
definition shooting_gap where
  "shooting_gap p = p * fst (crossing0 p) - p * fst (crossing1 p)"
lemma bracket_order:
  "Pocket3_D10_Second_Wall_Uniform.L \<le> lower" "lower < upper" "upper \<le> Pocket3_D10_Second_Wall_Uniform.R"
  by (simp_all add: Pocket3_D10_Second_Wall_Uniform.L_def Pocket3_D10_Second_Wall_Uniform.R_def lower_def upper_def frac_less_eq frac_le_eq)
theorem shooting_gap_signs:
  "shooting_gap lower < 0" "0 < shooting_gap upper"
proof -
  have ends: "lower \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}" "upper \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}"
    using bracket_order by auto
  have order: "fst (crossing0 lower) < fst (crossing1 lower)"
      "fst (crossing1 upper) < fst (crossing0 upper)"
    using uniform_endpoint_signs crossing_shot0[OF ends(1)] crossing_shot1[OF ends(1)]
      crossing_shot0[OF ends(2)] crossing_shot1[OF ends(2)]
    unfolding lower_def upper_def by blast+
  from Pocket3_D10_Second_Wall_Uniform.p_range(1)[OF ends(1)] Pocket3_D10_Second_Wall_Uniform.p_range(1)[OF ends(2)] order
  show "shooting_gap lower < 0" "0 < shooting_gap upper"
    unfolding shooting_gap_def by (simp_all add: mult_strict_left_mono)
qed
lemma shooting_gap_continuous:
  "continuous_on {lower..upper} shooting_gap"
proof -
  have c0: "continuous_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. p * fst (crossing0 p))"
    using crossing_spec0 by blast
  have c1: "continuous_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. p * fst (crossing1 p))"
    using crossing_spec1 by blast
  have c: "continuous_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} shooting_gap" unfolding shooting_gap_def
    by (rule continuous_on_diff[OF c0 c1])
  have "{lower..upper} \<subseteq> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}" using bracket_order by auto
  from continuous_on_subset[OF c this] show ?thesis .
qed
lemma shooting_gap_increasing:
  "strict_mono_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} shooting_gap"
proof (rule strict_mono_onI)
  fix p q
  assume p: "p \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}" and q: "q \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}" and pq: "p < q"
  have left: "strict_mono_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. p * fst (crossing0 p))"
    using crossing_spec0 by simp
  have right: "strict_mono_on {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R} (\<lambda>p. -(p * fst (crossing1 p)))"
    using crossing_spec1 by simp
  from strict_mono_onD[OF left p q pq] strict_mono_onD[OF right p q pq]
  show "shooting_gap p < shooting_gap q" by (simp add: shooting_gap_def; linarith)
qed
theorem pocket3_d10_second_wall_unique_from_gap:
  "\<exists>p. lower < p \<and> p < upper \<and> shooting_gap p = 0 \<and>
    (\<forall>q\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. shooting_gap q = 0 \<longrightarrow> q = p)"
  by (rule wall_unique_gap_from_signs[OF bracket_order shooting_gap_continuous
    shooting_gap_increasing shooting_gap_signs])
lemma wall_crossings_agree:
  assumes p: "p \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}"
  shows "shooting_gap p = 0 \<longleftrightarrow> crossing0 p = crossing1 p"
proof -
  have p0: "0 < p" by (rule Pocket3_D10_Second_Wall_Uniform.p_range(1)[OF p])
  have sect: "snd (crossing0 p) = 0" "snd (crossing1 p) = 0"
    using crossing_shot0[OF p] crossing_shot1[OF p]
    unfolding model.wall_shot_at_def Pocket3_D10_Second_Wall_Uniform.section0_def Pocket3_D10_Second_Wall_Uniform.section1_def
    by (auto simp: wall_rung_def rung_contains_def)
  show ?thesis using p0 sect unfolding shooting_gap_def
    by (auto simp: prod_eq_iff right_diff_distrib[symmetric])
qed
theorem pocket3_d10_second_wall_unique:
  "\<exists>p. lower < p \<and> p < upper \<and> crossing0 p = crossing1 p \<and>
    (\<forall>q\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. crossing0 q = crossing1 q \<longrightarrow> q = p)"
  using pocket3_d10_second_wall_unique_from_gap bracket_order wall_crossings_agree by auto
lemma wall_crossing_orbit:
  assumes p: "p \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}" and match: "crossing0 p = crossing1 p"
  shows "model.wall_connecting_orbit (smul p Pocket3_D10_Second_Wall_Uniform.A) Pocket3_D10_Second_Wall_Uniform.B
    (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1) (crossing0 p)"
proof -
  have U: "model.wall_shot_at (smul p Pocket3_D10_Second_Wall_Uniform.A) Pocket3_D10_Second_Wall_Uniform.B (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0)
    (wall_physical_rung p Pocket3_D10_Second_Wall_Uniform.section0) (crossing0 p)"
    using crossing_shot0[OF p] by (simp add: Pocket3_D10_Second_Wall_Uniform.A0_def Pocket3_D10_Second_Wall_Uniform.B0_def smul_def)
  have S: "model.wall_shot_at (wall_reverse_poly (smul p Pocket3_D10_Second_Wall_Uniform.A)) (wall_reverse_poly Pocket3_D10_Second_Wall_Uniform.B)
    (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1) (wall_physical_rung p Pocket3_D10_Second_Wall_Uniform.section1) (crossing0 p)"
    using crossing_shot1[OF p] match by (simp add: Pocket3_D10_Second_Wall_Uniform.A1_def Pocket3_D10_Second_Wall_Uniform.B1_def pcomp_smul smul_smul_eq)
  show ?thesis by (rule model.wall_join_shots[OF U S]) (simp add: Pocket3_D10_Second_Wall_Uniform.section0_def)
qed
theorem pocket3_d10_second_wall_connection:
  "\<exists>p. lower < p \<and> p < upper \<and> crossing0 p = crossing1 p \<and>
    model.wall_connecting_orbit (smul p Pocket3_D10_Second_Wall_Uniform.A) Pocket3_D10_Second_Wall_Uniform.B
      (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1) (crossing0 p) \<and>
    (\<forall>q\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. crossing0 q = crossing1 q \<longrightarrow> q = p)"
proof -
  from pocket3_d10_second_wall_unique obtain p where
    p: "lower < p" "p < upper" "crossing0 p = crossing1 p"
      "\<forall>q\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. crossing0 q = crossing1 q \<longrightarrow> q = p" by blast
  have pin: "p \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}" using p bracket_order by auto
  from p wall_crossing_orbit[OF pin p(3)] show ?thesis by blast
qed
lemma shooting_gap_positive_derivative:
  assumes "p \<in> {Pocket3_D10_Second_Wall_Uniform.L<..<Pocket3_D10_Second_Wall_Uniform.R}"
  shows "\<exists>D>0. (shooting_gap has_real_derivative D) (at p)"
proof -
  obtain d0 where d0: "0 < d0" "((\<lambda>q. q * fst (crossing0 q)) has_real_derivative d0) (at p)"
    using crossing_spec0 assms by (simp; blast)
  obtain d1 where d1: "0 < d1" "((\<lambda>q. -(q * fst (crossing1 q))) has_real_derivative d1) (at p)"
    using crossing_spec1 assms by (simp; blast)
  have gap: "shooting_gap = (\<lambda>q. q * fst (crossing0 q) - q * fst (crossing1 q))"
    by (rule ext) (simp add: shooting_gap_def)
  from DERIV_add[OF d0(2) d1(2)] have "(shooting_gap has_real_derivative d0+d1) (at p)"
    by (simp add: gap)
  with d0(1) d1(1) show ?thesis by (intro exI[of _ "d0+d1"]) simp
qed
theorem pocket3_d10_second_wall_transverse:
  "\<exists>p D. lower < p \<and> p < upper \<and> 0 < D \<and>
    (shooting_gap has_real_derivative D) (at p) \<and> shooting_gap p = 0 \<and>
    model.wall_connecting_orbit (smul p Pocket3_D10_Second_Wall_Uniform.A) Pocket3_D10_Second_Wall_Uniform.B
      (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1) (crossing0 p) \<and>
    (\<forall>q\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. shooting_gap q = 0 \<longrightarrow> q = p)"
proof -
  from pocket3_d10_second_wall_connection obtain p where
    p: "lower < p" "p < upper" "crossing0 p = crossing1 p"
    and orbit: "model.wall_connecting_orbit (smul p Pocket3_D10_Second_Wall_Uniform.A) Pocket3_D10_Second_Wall_Uniform.B
      (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch0) (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1) (crossing0 p)"
    and unique: "\<forall>q\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. crossing0 q = crossing1 q \<longrightarrow> q = p" by blast
  have inside: "p \<in> {Pocket3_D10_Second_Wall_Uniform.L<..<Pocket3_D10_Second_Wall_Uniform.R}" using p bracket_order by auto
  have pin: "p \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}" using inside by auto
  with p unique wall_crossings_agree have zero: "shooting_gap p = 0"
    "\<forall>q\<in>{Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}. shooting_gap q = 0 \<longrightarrow> q = p" by blast+
  from p orbit zero shooting_gap_positive_derivative[OF inside] show ?thesis by blast
qed
ML \<open>
  val _ = Thm.consolidate @{thms endpoint_identity0 endpoint_identity1
    endpoint_identity2 endpoint_identity3 shooting_gap_signs pocket3_d10_second_wall_transverse};
  val connection = @{thm pocket3_d10_second_wall_transverse};
  val _ = if Thm.nprems_of connection = 0 andalso null (Thm.hyps_of connection) then ()
    else error "Wall transversality has undischarged hypotheses";
  val _ = writeln "SPONG_WALL_ENDPOINT_LINKS_CHECKED";
\<close>
end
