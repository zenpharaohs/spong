theory Gradient_Flow
  imports Spong_Uphill.Continuation "Ordinary_Differential_Equations.Flow"
begin

context model
begin

definition gradient_flow_field :: "real \<times> real \<Rightarrow> real \<times> real" where
  "gradient_flow_field z = (Fa (fst z) (snd z), Fb (fst z) (snd z))"

definition gradient_flow_derivative where
  "gradient_flow_derivative z h =
    (2 * pev (pder pB) (snd z) * snd h -
      2 * (fst h * pev pA (snd z) + fst z * pev (pder pA) (snd z) * snd h),
     2 * (fst h * pev (pder pB) (snd z) + fst z * pev (pder (pder pB)) (snd z) * snd h) -
      (2 * fst z * fst h * pev (pder pA) (snd z) + (fst z)^2 * pev (pder (pder pA)) (snd z) * snd h))"

lemma gradient_flow_has_derivative:
  "(gradient_flow_field has_derivative gradient_flow_derivative z) (at z)"
proof -
  have snd_pev:
    "((\<lambda>z. pev p (snd z)) has_derivative (\<lambda>h. pev (pder p) (snd z) * snd h)) (at z)"
    for p
  proof -
    from pev_pder[of p "snd z"] have "(pev p has_derivative ((*) (pev (pder p) (snd z)))) (at (snd z))"
      by (simp only: has_field_derivative_def)
    from has_derivative_compose[OF has_derivative_snd[OF has_derivative_ident] this] show ?thesis
      by (simp add: mult.commute)
  qed
  show ?thesis unfolding gradient_flow_field_def gradient_flow_derivative_def Fa_def Fb_def
    by (auto intro!: derivative_eq_intros snd_pev simp: algebra_simps power2_eq_square)
qed

lemma gradient_flow_derivative_continuous:
  "continuous_on S (\<lambda>z. Blinfun (gradient_flow_derivative z))"
proof (rule continuous_on_blinfun_componentwise)
  fix i :: "real \<times> real"
  assume "i \<in> Basis"
  have lin: "blinfun_apply (Blinfun (gradient_flow_derivative z)) = gradient_flow_derivative z" for z
    by (rule bounded_linear_Blinfun_apply[OF has_derivative_bounded_linear[OF gradient_flow_has_derivative]])
  have p: "continuous_on (snd ` S) (pev q)" for q
    by (intro continuous_at_imp_continuous_on ballI pev_cont)
  have ev: "continuous_on S (\<lambda>z. pev q (snd z))" for q
    using continuous_on_compose[OF continuous_on_snd p[of q]] by (simp add: comp_def)
  show "continuous_on S (\<lambda>z. Blinfun (gradient_flow_derivative z) i)"
    unfolding lin gradient_flow_derivative_def by (intro continuous_intros ev)
qed

lemma gradient_flow_local_lipschitz:
  "local_lipschitz (UNIV :: real set) UNIV (\<lambda>_. gradient_flow_field)"
proof (rule c1_implies_local_lipschitz[where f'="\<lambda>(t,z). Blinfun (gradient_flow_derivative z)"])
  fix t :: real and z :: "real \<times> real"
  assume "t \<in> UNIV" "z \<in> UNIV"
  show "(gradient_flow_field has_derivative blinfun_apply ((\<lambda>(t,z). Blinfun (gradient_flow_derivative z)) (t,z))) (at z)"
    using gradient_flow_has_derivative[of z]
    by (simp add: bounded_linear_Blinfun_apply has_derivative_bounded_linear)
next
  show "continuous_on ((UNIV :: real set) \<times> UNIV) (\<lambda>(t,z). Blinfun (gradient_flow_derivative z))"
    unfolding split_beta'
    by (rule continuous_on_compose2[where f=snd and t=UNIV])
      (rule gradient_flow_derivative_continuous, rule continuous_on_snd[OF continuous_on_id], rule subset_UNIV)
qed simp_all

sublocale gradient: ll_on_open UNIV "\<lambda>_. gradient_flow_field" UNIV
  by unfold_locales (auto intro: gradient_flow_local_lipschitz)

lemma gradient_flow_initial [simp]: "gradient.flow t0 z t0 = z"
  by (rule gradient.flow_initial_time) simp_all

lemma gradient_flow_orbit:
  assumes "S \<subseteq> gradient.existence_ivl t0 z"
  shows "orbit_on S (\<lambda>t. fst (gradient.flow t0 z t)) (\<lambda>t. snd (gradient.flow t0 z t))"
  unfolding orbit_on_def
proof (intro ballI conjI)
  fix t assume t: "t \<in> S"
  let ?f = "gradient.flow t0 z"
  have d: "(?f has_derivative (\<lambda>x. x *\<^sub>R gradient_flow_field (?f t))) (at t)"
    using gradient.flow_has_vector_derivative[OF subsetD[OF assms t]]
    by (simp add: has_vector_derivative_def)
  have f: "(fst has_derivative fst) (at (?f t))"
    by (rule bounded_linear.has_derivative[OF bounded_linear_fst has_derivative_ident])
  have s: "(snd has_derivative snd) (at (?f t))"
    by (rule bounded_linear.has_derivative[OF bounded_linear_snd has_derivative_ident])
  have d1: "((\<lambda>t. fst (?f t)) has_derivative (\<lambda>x. Fa (fst (?f t)) (snd (?f t)) * x)) (at t)"
    using has_derivative_compose[OF d f] unfolding gradient_flow_field_def by (simp add: mult.commute)
  have d2: "((\<lambda>t. snd (?f t)) has_derivative (\<lambda>x. Fb (fst (?f t)) (snd (?f t)) * x)) (at t)"
    using has_derivative_compose[OF d s] unfolding gradient_flow_field_def by (simp add: mult.commute)
  show "((\<lambda>t. fst (?f t)) has_real_derivative
    2 * pev pB (snd (?f t)) - 2 * fst (?f t) * pev pA (snd (?f t))) (at t)"
    using d1 by (simp add: has_field_derivative_def Fa_def)
  show "((\<lambda>t. snd (?f t)) has_real_derivative
    2 * fst (?f t) * pev (pder pB) (snd (?f t)) - (fst (?f t))^2 * pev (pder pA) (snd (?f t))) (at t)"
    using d2 by (simp add: has_field_derivative_def Fb_def)
qed

theorem gradient_flow_forward_complete:
  assumes low: "\<And>a b. m \<le> L a b"
  shows "{t0..} \<subseteq> gradient.existence_ivl t0 z"
proof
  fix T assume T: "T \<in> {t0..}"
  let ?f = "gradient.flow t0 z"
  let ?E = "gradient.existence_ivl t0 z"
  let ?B = "cball z (sqrt ((T-t0) * (L (fst z) (snd z) - m)))"
  have t0: "t0 \<in> ?E" by (simp add: gradient.existence_ivl_initial_time)
  have initial: "?f t0 = z" by (simp add: gradient.flow_initial_time)
  have seg: "{t0..T} \<subseteq> ?E"
  proof (rule gradient.subset_mem_compact_implies_subset_existence_interval[where K="?B"])
    fix t assume t: "t \<in> {t0..T}" "t \<in> ?E"
    have within: "{t0..t} \<subseteq> ?E"
      using gradient.segment_subset_existence_ivl[OF t0 t(2)] t by (simp add: closed_segment_eq_real_ivl)
    have before: "t0 \<le> t" using t by simp
    have bound: "(fst (?f t) - fst z)^2 + (snd (?f t) - snd z)^2 \<le>
      (t-t0) * (L (fst z) (snd z) - L (fst (?f t)) (snd (?f t)))"
      using orbit_displacement_squared[OF gradient_flow_orbit[OF within] before]
      by (simp add: initial)
    have step: "0 \<le> t-t0" "t-t0 \<le> T-t0" using t by simp_all
    have "(t-t0) * (L (fst z) (snd z) - L (fst (?f t)) (snd (?f t))) \<le>
      (t-t0) * (L (fst z) (snd z) - m)"
      by (rule mult_left_mono) (use low step in auto)
    also have "... \<le> (T-t0) * (L (fst z) (snd z) - m)"
      by (rule mult_right_mono[OF step(2)]) (use low in auto)
    finally have final_bound: "(t-t0) * (L (fst z) (snd z) - L (fst (?f t)) (snd (?f t))) \<le>
      (T-t0) * (L (fst z) (snd z) - m)" .
    have dsq: "(fst (?f t) - fst z)^2 + (snd (?f t) - snd z)^2 \<le> (T-t0) * (L (fst z) (snd z) - m)"
      by (rule order_trans[OF bound final_bound])
    show "?f t \<in> ?B" using real_sqrt_le_mono[OF dsq]
      by (simp add: dist_prod_def dist_real_def power2_diff algebra_simps)
  qed (use T in \<open>auto simp: is_interval_cc intro: compact_cball\<close>)
  with T show "T \<in> ?E" by auto
qed

end

end
