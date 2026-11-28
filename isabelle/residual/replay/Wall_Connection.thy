theory Wall_Connection
  imports Wall_Parameter Inward_Tail
begin

abbreviation wall_reverse_poly where
  "wall_reverse_poly P \<equiv> smul (-1) (pcomp P [0,-1])"

definition wall_reflect_point :: "real \<times> real \<Rightarrow> real \<times> real" where
  "wall_reflect_point z = (fst z, - snd z)"

lemma wall_reflect_bounded_linear: "bounded_linear wall_reflect_point"
  unfolding wall_reflect_point_def
  by (intro bounded_linear_Pair bounded_linear_fst bounded_linear_minus bounded_linear_snd)

lemma wall_reverse_poly_eval:
  "pev (wall_reverse_poly P) b = - pev P (-b)"
  "pev (pder (wall_reverse_poly P)) b = pev (pder P) (-b)"
  "pev (pder (pder (wall_reverse_poly P))) b = - pev (pder (pder P)) (-b)"
proof -
  show "pev (wall_reverse_poly P) b = - pev P (-b)" by simp
  have first: "pev (pder (wall_reverse_poly P)) t = pev (pder P) (-t)" for t
    by (simp add: wall_pder_smul pev_b_reflection_derivative)
  then show "pev (pder (wall_reverse_poly P)) b = pev (pder P) (-b)" .
  have inner: "((\<lambda>t::real. -t) has_real_derivative -1) (at b)"
    using DERIV_minus[OF DERIV_ident, of b] by simp
  have d: "((\<lambda>t. pev (pder P) (-t)) has_real_derivative - pev (pder (pder P)) (-b)) (at b)"
    using DERIV_chain2[OF pev_pder[of "pder P" "-b"] inner] by simp
  have eq: "pev (pder (wall_reverse_poly P)) = (\<lambda>t. pev (pder P) (-t))" by (rule ext) (rule first)
  show "pev (pder (pder (wall_reverse_poly P))) b = - pev (pder (pder P)) (-b)"
    by (rule DERIV_unique[OF pev_pder]) (simp only: eq d)
qed

context model
begin

definition wall_saddle_in_launch where
  "wall_saddle_in_launch W z \<longleftrightarrow>
    wall_saddle_at pA pB W (fst z) (snd z) \<and> hessian_det (fst z) (snd z) < 0"

lemma wall_shot_at_rebase:
  assumes shot: "wall_shot_at W R q"
  obtains s where "wall_saddle_in_launch W s" "snd s < snd q"
    "wall_rung R q" "{..0} \<subseteq> gradient.existence_ivl 0 q"
    "(gradient.flow 0 q \<longlongrightarrow> s) at_bot"
proof -
  from shot obtain x y z T where s: "wall_saddle_in_launch W (x,y)"
    and T: "0 \<le> T" "{..T} \<subseteq> gradient.existence_ivl 0 z"
    and lim: "(gradient.flow 0 z \<longlongrightarrow> (x,y)) at_bot"
    and q: "q = gradient.flow 0 z T" "wall_rung R q"
    and cone: "wall_past_cone y x (fst (wl_rung W)) (fst (wl_slopes W)) (snd (wl_slopes W)) z"
    and speed: "\<forall>t\<in>{0..T}. 0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))"
    unfolding wall_shot_at_def wall_saddle_in_launch_def wall_saddle_at_def by auto
  let ?f = "gradient.flow 0 z"
  let ?u = "\<lambda>t. ?f (T+t)"
  have shifted: "(?u has_vderiv_on (\<lambda>t. gradient_flow_field (?u t))) {..0}"
    unfolding has_vderiv_on_def
  proof (intro ballI)
    fix t :: real assume "t \<in> {..0}"
    then have "T+t \<in> gradient.existence_ivl 0 z" using T(2) by auto
    note d = gradient.flow_has_vector_derivative[OF this]
    have inner: "((\<lambda>u. T+u) has_vector_derivative 1) (at t)" by (auto intro!: derivative_eq_intros)
    from vector_diff_chain_at[OF inner d] have
      "(?u has_vector_derivative gradient_flow_field (?u t)) (at t)" by (simp add: o_def)
    then show "(?u has_vector_derivative gradient_flow_field (?u t)) (at t within {..0})"
      by (rule has_vector_derivative_at_within)
  qed
  have ivl: "is_interval {..(0::real)}" by (auto simp: is_interval_def)
  have start: "?u 0 = q" using q by simp
  have zero: "(0::real) \<in> {..0}" by simp
  note path = gradient.maximal_existence_flowI[OF shifted _ start ivl zero subset_UNIV]
  have shift: "filterlim (\<lambda>t. T+t) at_bot at_bot"
    using filterlim_tendsto_add_at_bot_iff[OF tendsto_const[of T], where g=id] by (simp add: filterlim_ident)
  have end_lim: "(?u \<longlongrightarrow> (x,y)) at_bot" by (rule filterlim_compose[OF lim shift])
  have same: "eventually (\<lambda>t. ?u t = gradient.flow 0 q t) at_bot"
    using eventually_le_at_bot[of 0] by (rule eventually_mono) (simp add: path(2))
  have past: "(gradient.flow 0 q \<longlongrightarrow> (x,y)) at_bot"
    by (rule Lim_transform_eventually[OF end_lim same])
  have above: "y < snd (?f 0)" using cone unfolding wall_past_cone_def by auto
  have "snd (?f 0) \<le> snd (?f T)"
  proof (cases "0 < T")
    case True
    have "snd (?f 0) < snd (?f T)"
    proof (rule DERIV_pos_imp_increasing[where f="\<lambda>t. snd (?f t)", OF True])
      fix t assume t: "0 \<le> t" "t \<le> T"
      from t T(2) have "t \<in> gradient.existence_ivl 0 z" by auto
      with gradient_flow_orbit[of "{t}" 0 z] have der:
        "((\<lambda>u. snd (?f u)) has_real_derivative Fb (fst (?f t)) (snd (?f t))) (at t)"
        by (simp add: orbit_on_def Fb_def)
      have "t \<in> {0..T}" using t by simp
      from speed[rule_format, OF this] der show
        "\<exists>d. ((\<lambda>u. snd (?f u)) has_real_derivative d) (at t) \<and> 0 < d"
        by (intro exI[of _ "Fb (fst (?f t)) (snd (?f t))"]) simp
    qed
    then show ?thesis by simp
  next
    case False with T(1) show ?thesis by simp
  qed
  with above q(1) have "snd (x,y) < snd q" by simp
  from s this q(2) path(1) past show thesis by (rule that) simp
qed

end

context model
begin

interpretation rev: model "wall_reverse_poly pA" "wall_reverse_poly pB" C .

lemma wall_reverse_field:
  "gradient_flow_field (wall_reflect_point z) = - wall_reflect_point (rev.gradient_flow_field z)"
  by (cases z) (simp add: gradient_flow_field_def rev.gradient_flow_field_def
      Fa_def Fb_def rev.Fa_def rev.Fb_def wall_reverse_poly_eval wall_reflect_point_def algebra_simps)

lemma wall_reverse_hessian:
  "hessian_det a (-b) = rev.hessian_det a b"
  by (simp add: hessian_det_def rev.hessian_det_def wall_reverse_poly_eval algebra_simps)

lemma wall_reverse_past:
  assumes past: "{..0} \<subseteq> rev.gradient.existence_ivl 0 q"
  shows "{0..} \<subseteq> gradient.existence_ivl 0 (wall_reflect_point q)"
    "\<And>t. 0 \<le> t \<Longrightarrow> gradient.flow 0 (wall_reflect_point q) t =
      wall_reflect_point (rev.gradient.flow 0 q (-t))"
proof -
  let ?f = "rev.gradient.flow 0 q"
  let ?u = "\<lambda>t. wall_reflect_point (?f (-t))"
  have d: "(?u has_vderiv_on (\<lambda>t. gradient_flow_field (?u t))) {0..}"
    unfolding has_vderiv_on_def
  proof (intro ballI)
    fix t :: real assume "t \<in> {0..}"
    with past have "-t \<in> rev.gradient.existence_ivl 0 q" by auto
    note f = rev.gradient.flow_has_vector_derivative[OF this]
    have inner: "((\<lambda>t::real. -t) has_vector_derivative -1) (at t)" by (auto intro!: derivative_eq_intros)
    from vector_diff_chain_at[OF inner f] have df:
      "((\<lambda>t. ?f (-t)) has_derivative (\<lambda>h. h *\<^sub>R (- rev.gradient_flow_field (?f (-t))))) (at t)"
      by (simp add: o_def has_vector_derivative_def)
    have mapD: "(\<lambda>h. wall_reflect_point (h *\<^sub>R (- rev.gradient_flow_field (?f (-t))))) =
      (\<lambda>h. h *\<^sub>R gradient_flow_field (?u t))"
      by (rule ext) (subst wall_reverse_field, simp add: wall_reflect_point_def)
    from bounded_linear.has_derivative[OF wall_reflect_bounded_linear df] have
      "(?u has_vector_derivative gradient_flow_field (?u t)) (at t)"
      by (simp only: has_vector_derivative_def mapD o_def)
    then show "(?u has_vector_derivative gradient_flow_field (?u t)) (at t within {0..})"
      by (rule has_vector_derivative_at_within)
  qed
  have ivl: "is_interval {0::real..}" by (auto simp: is_interval_def)
  have start: "?u 0 = wall_reflect_point q" by simp
  have zero: "(0::real) \<in> {0..}" by simp
  note path = gradient.maximal_existence_flowI[OF d _ start ivl zero subset_UNIV]
  show "{0..} \<subseteq> gradient.existence_ivl 0 (wall_reflect_point q)" by (rule path(1)) simp
  fix t :: real assume "0 \<le> t"
  then show "gradient.flow 0 (wall_reflect_point q) t = ?u t" by (intro path(2)) simp_all
qed

definition wall_connecting_orbit where
  "wall_connecting_orbit W V q \<longleftrightarrow>
    snd q = 0 \<and> gradient.existence_ivl 0 q = UNIV \<and>
    orbit_on UNIV (\<lambda>t. fst (gradient.flow 0 q t)) (\<lambda>t. snd (gradient.flow 0 q t)) \<and>
    (\<exists>s u. wall_saddle_in_launch W s \<and> rev.wall_saddle_in_launch V (wall_reflect_point u) \<and>
      snd s < 0 \<and> 0 < snd u \<and> gradient_flow_field u = 0 \<and>
      hessian_det (fst u) (snd u) < 0 \<and>
      (gradient.flow 0 q \<longlongrightarrow> s) at_bot \<and>
      (gradient.flow 0 q \<longlongrightarrow> u) at_top)"

theorem wall_join_shots:
  assumes U: "wall_shot_at W R q" and S: "rev.wall_shot_at V H q"
    and sect: "fst R = 0"
  shows "wall_connecting_orbit W V q"
proof -
  obtain s where
    s: "wall_saddle_in_launch W s" "snd s < snd q" "wall_rung R q"
    "{..0} \<subseteq> gradient.existence_ivl 0 q" "(gradient.flow 0 q \<longlongrightarrow> s) at_bot"
    by (rule wall_shot_at_rebase[OF U])
  obtain u where
    u: "rev.wall_saddle_in_launch V u" "snd u < snd q" "wall_rung H q"
    "{..0} \<subseteq> rev.gradient.existence_ivl 0 q" "(rev.gradient.flow 0 q \<longlongrightarrow> u) at_bot"
    by (rule rev.wall_shot_at_rebase[OF S])
  have b: "snd q = 0" using s(3) sect by (cases R) (simp add: wall_rung_def rung_contains_def split: prod.splits)
  have refl: "wall_reflect_point q = q" using b by (cases q) (simp add: wall_reflect_point_def)
  note forward = wall_reverse_past[OF u(4), unfolded refl]
  have all: "gradient.existence_ivl 0 q = UNIV"
  proof (rule equalityI[OF subset_UNIV], rule subsetI)
    fix t :: real
    have "t \<in> {..0} \<or> t \<in> {0..}" by auto
    with s(4) forward(1) show "t \<in> gradient.existence_ivl 0 q" by blast
  qed
  have orbit: "orbit_on UNIV (\<lambda>t. fst (gradient.flow 0 q t)) (\<lambda>t. snd (gradient.flow 0 q t))"
    by (rule gradient_flow_orbit) (simp add: all)
  let ?u = "wall_reflect_point u"
  from u have stat: "rev.gradient_flow_field u = 0" "rev.hessian_det (fst u) (snd u) < 0"
    unfolding rev.wall_saddle_in_launch_def wall_saddle_at_def by simp_all
  have saddle: "gradient_flow_field ?u = 0" "hessian_det (fst ?u) (snd ?u) < 0"
    using stat wall_reverse_field[of u] wall_reverse_hessian[of "fst u" "snd u"]
    by (simp_all add: wall_reflect_point_def zero_prod_def)
  have at_top: "((\<lambda>t. rev.gradient.flow 0 q (-t)) \<longlongrightarrow> u) at_top"
    by (rule filterlim_compose[OF u(5) filterlim_uminus_at_bot_at_top])
  from tendsto_Pair[OF tendsto_fst[OF at_top] tendsto_minus[OF tendsto_snd[OF at_top]]]
  have reflected: "((\<lambda>t. wall_reflect_point (rev.gradient.flow 0 q (-t))) \<longlongrightarrow> ?u) at_top"
    by (simp add: wall_reflect_point_def)
  have same: "eventually (\<lambda>t. wall_reflect_point (rev.gradient.flow 0 q (-t)) = gradient.flow 0 q t) at_top"
    using eventually_ge_at_top[of 0] by (rule eventually_mono) (simp add: forward(2))
  have limit: "(gradient.flow 0 q \<longlongrightarrow> ?u) at_top"
    by (rule Lim_transform_eventually[OF reflected same])
  have "rev.wall_saddle_in_launch V (wall_reflect_point ?u)" using u(1) by (simp add: wall_reflect_point_def)
  with b all orbit s(1,2,5) u(2) saddle limit show ?thesis
    unfolding wall_connecting_orbit_def by (intro conjI exI[of _ s] exI[of _ "?u"]) (simp_all add: wall_reflect_point_def)
qed

end

end
