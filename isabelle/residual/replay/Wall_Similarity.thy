theory Wall_Similarity
  imports Wall_Connection
begin

text \<open>
  A spatial similarity and a positive loss scaling preserve a saddle connection.
  The time parameter changes by a positive constant.
\<close>

lemma wall_affine_pev:
  "pev (pder (pcomp P [c,v])) y = v * pev (pder P) (c + v * y)"
proof -
  have d: "((\<lambda>x. c + v * x) has_real_derivative v) (at y)"
    by (auto intro!: derivative_eq_intros)
  have eq: "pev (pcomp P [c,v]) = (\<lambda>x. pev P (c + v * x))"
    by (rule ext) (simp add: mult.commute)
  have e: "((\<lambda>x. pev P (c + v * x)) has_real_derivative v * pev (pder P) (c + v * y)) (at y)"
    using DERIV_chain2[OF pev_pder d, of P] by (simp add: mult.commute)
  show ?thesis by (rule DERIV_unique[OF pev_pder]) (simp only: eq e)
qed

definition wall_similarity_A where
  "wall_similarity_A j u v c P = smul (j * u\<^sup>2) (pcomp P [c,v])"

definition wall_similarity_B where
  "wall_similarity_B j u v c P = smul (j * u) (pcomp P [c,v])"

context
  fixes A B :: "real list" and j u v c :: real
  assumes positive: "0 < j * u\<^sup>2" and isometry: "v\<^sup>2 = u\<^sup>2"
begin

interpretation base: model A B C for C .
interpretation chart: model "wall_similarity_A j u v c A" "wall_similarity_B j u v c B" C for C .

lemma wall_similarity_field:
  "chart.Fa a b = j * u * base.Fa (u * a) (c+v * b)"
  "chart.Fb a b = j * v * base.Fb (u * a) (c+v * b)"
  by (simp_all add: wall_similarity_A_def wall_similarity_B_def wall_pder_smul
      wall_affine_pev planar_field.Fa_def planar_field.Fb_def power2_eq_square algebra_simps)

lemma wall_similarity_hessian:
  "chart.hessian_det a b = (j * u\<^sup>2)^2 * base.hessian_det (u * a) (c+v * b)"
proof -
  have second: "pev (pder (pder (pcomp P [c,v]))) b = v\<^sup>2 * pev (pder (pder P)) (c + v * b)" for P
  proof -
    have d: "((\<lambda>x. c + v * x) has_real_derivative v) (at b)"
      by (auto intro!: derivative_eq_intros)
    have eq: "pev (pder (pcomp P [c,v])) = (\<lambda>x. v * pev (pder P) (c+v * x))"
      by (rule ext) (rule wall_affine_pev)
    have d': "((\<lambda>x. pev (pder P) (c+v * x)) has_real_derivative
        pev (pder (pder P)) (c+v * b) * v) (at b)"
      by (rule DERIV_chain2[OF pev_pder d])
    have e: "((\<lambda>x. v * pev (pder P) (c+v * x)) has_real_derivative
        v\<^sup>2 * pev (pder (pder P)) (c+v * b)) (at b)"
      using DERIV_cmult[OF d', of v] by (simp add: power2_eq_square algebra_simps)
    show ?thesis by (rule DERIV_unique[OF pev_pder]) (simp only: eq e)
  qed
  from isometry have "v = u \<or> v = -u" by (simp add: power2_eq_iff)
  then show ?thesis
    unfolding model.hessian_det_def wall_similarity_A_def wall_similarity_B_def
      wall_pder_smul pev_smul wall_affine_pev second pev_pcomp pev.simps
    by (elim disjE; simp add: power2_eq_square algebra_simps)
qed

abbreviation wall_similarity_map where
  "wall_similarity_map z \<equiv> (u * fst z, c + v * snd z)"

lemma wall_similarity_saddle:
  assumes stat: "chart.gradient_flow_field z = 0"
    and det: "chart.hessian_det (fst z) (snd z) < 0"
  shows "base.gradient_flow_field (wall_similarity_map z) = 0"
    "base.hessian_det (fst (wall_similarity_map z)) (snd (wall_similarity_map z)) < 0"
proof -
  have "j \<noteq> 0" "u \<noteq> 0" using positive by auto
  moreover have "v \<noteq> 0" using isometry calculation by auto
  ultimately show "base.gradient_flow_field (wall_similarity_map z) = 0"
    using stat by (simp add: chart.gradient_flow_field_def base.gradient_flow_field_def
        wall_similarity_field zero_prod_def)
  show "base.hessian_det (fst (wall_similarity_map z)) (snd (wall_similarity_map z)) < 0"
    using det zero_less_power[OF positive, of 2]
    by (simp add: wall_similarity_hessian mult_less_0_iff)
qed

theorem wall_similarity_connection:
  assumes connection: "chart.wall_connecting_orbit W V q"
  shows "\<exists>z s t. z 0 = wall_similarity_map q \<and>
    snd (z 0) = c \<and>
    base.orbit_on UNIV (fst \<circ> z) (snd \<circ> z) \<and>
    (z \<longlongrightarrow> wall_similarity_map s) at_bot \<and>
    (z \<longlongrightarrow> wall_similarity_map t) at_top \<and>
    base.gradient_flow_field (wall_similarity_map s) = 0 \<and>
    base.gradient_flow_field (wall_similarity_map t) = 0 \<and>
    base.hessian_det (fst (wall_similarity_map s)) (snd (wall_similarity_map s)) < 0 \<and>
    base.hessian_det (fst (wall_similarity_map t)) (snd (wall_similarity_map t)) < 0 \<and>
    chart.wall_saddle_in_launch W s \<and>
    model.wall_saddle_in_launch (wall_reverse_poly (wall_similarity_A j u v c A))
      (wall_reverse_poly (wall_similarity_B j u v c B)) V (wall_reflect_point t)"
proof -
  let ?inv = "inverse (j * u\<^sup>2)"
  let ?f = "chart.gradient.flow 0 q"
  let ?z = "wall_similarity_map \<circ> ?f \<circ> ((*) ?inv)"
  from connection obtain s t where
    q: "snd q = 0" and orb: "chart.orbit_on UNIV (fst \<circ> ?f) (snd \<circ> ?f)"
    and s: "chart.wall_saddle_in_launch W s"
    and t: "model.wall_saddle_in_launch (wall_reverse_poly (wall_similarity_A j u v c A))
      (wall_reverse_poly (wall_similarity_B j u v c B)) V (wall_reflect_point t)"
    and stat: "chart.gradient_flow_field t = 0"
    and det: "chart.hessian_det (fst t) (snd t) < 0"
    and lims: "(?f \<longlongrightarrow> s) at_bot" "(?f \<longlongrightarrow> t) at_top"
    unfolding chart.wall_connecting_orbit_def comp_def by blast
  have ip: "0 < ?inv" by (rule positive_imp_inverse_positive[OF positive])
  have scale: "u * (j * u * X * ?inv) = X" "v * (j * v * X * ?inv) = X" for X
  proof -
    have j: "j \<noteq> 0" and u: "u \<noteq> 0" using positive by auto
    show "u * (j * u * X * ?inv) = X" using j u by (simp add: power2_eq_square field_simps)
    show "v * (j * v * X * ?inv) = X"
      using j u isometry by (simp add: power2_eq_square field_simps)
  qed
  have dx: "((fst \<circ> ?f) has_real_derivative chart.Fa (fst (?f r)) (snd (?f r))) (at r)"
    and dy: "((snd \<circ> ?f) has_real_derivative chart.Fb (fst (?f r)) (snd (?f r))) (at r)" for r
    using orb by (simp_all add: chart.orbit_on_def chart.Fa_def chart.Fb_def comp_def)
  have orig_a: "((fst \<circ> ?z) has_real_derivative base.Fa (fst (?z r)) (snd (?z r))) (at r)"
    and orig_b: "((snd \<circ> ?z) has_real_derivative base.Fb (fst (?z r)) (snd (?z r))) (at r)" for r
  proof -
    have d: "((\<lambda>r. ?inv * r) has_real_derivative ?inv) (at r)"
      by (auto intro!: derivative_eq_intros)
    note da = DERIV_chain2[OF dx d]
    note db = DERIV_chain2[OF dy d]
    show "((fst \<circ> ?z) has_real_derivative base.Fa (fst (?z r)) (snd (?z r))) (at r)"
      using DERIV_cmult[OF da, of u] by (simp only: wall_similarity_field scale comp_def fst_conv snd_conv)
    show "((snd \<circ> ?z) has_real_derivative base.Fb (fst (?z r)) (snd (?z r))) (at r)"
      using DERIV_add[OF DERIV_const[of c] DERIV_cmult[OF db, of v]]
      by (simp only: wall_similarity_field scale comp_def fst_conv snd_conv add_0)
  qed
  have original: "base.orbit_on UNIV (fst \<circ> ?z) (snd \<circ> ?z)"
    using orig_a orig_b by (simp add: base.orbit_on_def base.Fa_def base.Fb_def comp_def)
  have change: "filterlim (\<lambda>r. ?inv * r) at_bot at_bot" "filterlim (\<lambda>r. ?inv * r) at_top at_top"
    using ip by (auto intro!: filterlim_tendsto_pos_mult_at_bot filterlim_tendsto_pos_mult_at_top
        tendsto_const filterlim_ident)
  have map_limit: "((\<lambda>r. wall_similarity_map (f r)) \<longlongrightarrow> wall_similarity_map p) F"
    if lim: "(f \<longlongrightarrow> p) F" for f p F
    by (intro tendsto_Pair tendsto_mult tendsto_add tendsto_const tendsto_fst[OF lim] tendsto_snd[OF lim])
  have lim: "(?z \<longlongrightarrow> wall_similarity_map s) at_bot"
      "(?z \<longlongrightarrow> wall_similarity_map t) at_top"
    using map_limit[OF filterlim_compose[OF lims(1) change(1)]]
      map_limit[OF filterlim_compose[OF lims(2) change(2)]]
    by (simp_all only: comp_def)
  have stat_s: "chart.gradient_flow_field s = 0" and det_s: "chart.hessian_det (fst s) (snd s) < 0"
    using s unfolding chart.wall_saddle_in_launch_def wall_saddle_at_def
    by (cases s; simp)+
  show ?thesis using original lim wall_similarity_saddle[OF stat_s det_s]
      wall_similarity_saddle[OF stat det] s t q
    by (intro exI[of _ ?z] exI[of _ s] exI[of _ t]) (simp add: comp_def)
qed

end

end
