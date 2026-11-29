theory Pocket3_D10_Normalized_Pair
  imports "Pocket3_D10_Exact_Strip"
    "Pocket3_D10_Saddle_Direction"
begin

context
  fixes p e :: real
begin

interpretation S: model "smul p A" "smul e B" C .
interpretation N: model A "smul e B" 0 .

abbreviation norm_map where "norm_map z \<equiv> (p * e * fst z,snd z)"
abbreviation norm_path where "norm_path z \<equiv> (\<lambda>t. norm_map (D.gradient.flow p 0 z (p * t)))"

lemma normalize_pair_data:
  assumes pair: "degree10_complete_pair i p z s t"
    and sign: "e = 1 \<or> e = -1"
  shows "\<And>u. ((\<lambda>v. fst (norm_path z v)) has_real_derivative
      p^2 * N.Fa (fst (norm_path z u)) (snd (norm_path z u))) (at u)"
    and "\<And>u. ((\<lambda>v. snd (norm_path z v)) has_real_derivative
      N.Fb (fst (norm_path z u)) (snd (norm_path z u))) (at u)"
    and "(norm_path z \<longlongrightarrow> norm_map s) at_bot"
    and "(norm_path z \<longlongrightarrow> norm_map t) at_top"
    and "N.gradient_flow_field (norm_map s) = 0" "N.gradient_flow_field (norm_map t) = 0"
    and "N.hessian_det (fst (norm_map s)) (snd s) < 0"
    and "N.hessian_det (fst (norm_map t)) (snd t) < 0"
proof -
  from pair have p: "0 < p" and all: "D.gradient.existence_ivl p 0 z = UNIV"
    and lim: "(D.gradient.flow p 0 z \<longlongrightarrow> s) at_bot"
      "(D.gradient.flow p 0 z \<longlongrightarrow> t) at_top"
    and stat: "D.gradient_flow_field p s = 0" "D.gradient_flow_field p t = 0"
    and det: "D.hessian_det p (fst s) (snd s) < 0" "D.hessian_det p (fst t) (snd t) < 0"
    unfolding degree10_complete_pair_def by blast+
  let ?q = "D.gradient.flow p 0 z"
  let ?a = "\<lambda>u. e * fst (?q u)"
  let ?b = "\<lambda>u. snd (?q u)"
  have orb: "S.orbit_on UNIV ?a ?b"
    by (rule signed_amplitude_orbit[OF sign D.gradient_flow_orbit]) (simp add: all)
  have deriv: "((\<lambda>v. fst (norm_path z v)) has_real_derivative
      p^2 * N.Fa (fst (norm_path z u)) (snd (norm_path z u))) (at u)"
    "((\<lambda>v. snd (norm_path z v)) has_real_derivative
      N.Fb (fst (norm_path z u)) (snd (norm_path z u))) (at u)" for u
  proof -
    from orb have da: "(?a has_real_derivative S.Fa (?a (p * u)) (?b (p * u))) (at (p * u))"
      and db: "(?b has_real_derivative S.Fb (?a (p * u)) (?b (p * u))) (at (p * u))"
      by (simp_all add: S.orbit_on_def S.Fa_def S.Fb_def)
    have scale: "((\<lambda>v::real. p * v) has_real_derivative p) (at u)"
      by (auto intro!: derivative_eq_intros)
    from wall_scale_field[OF p, of A "smul e B" "p*?a (p * u)" "?b (p * u)"] p
    have f: "S.Fa (?a (p * u)) (?b (p * u)) = N.Fa (p*?a (p * u)) (?b (p * u))"
      and g: "S.Fb (?a (p * u)) (?b (p * u)) = N.Fb (p*?a (p * u)) (?b (p * u)) / p"
      by simp_all
    show "((\<lambda>v. fst (norm_path z v)) has_real_derivative
        p^2 * N.Fa (fst (norm_path z u)) (snd (norm_path z u))) (at u)"
      using DERIV_cmult[OF DERIV_chain2[OF da scale], of p]
      by (simp add: f mult_ac power2_eq_square)
    show "((\<lambda>v. snd (norm_path z v)) has_real_derivative
        N.Fb (fst (norm_path z u)) (snd (norm_path z u))) (at u)"
      using DERIV_chain2[OF db scale] p by (simp add: g mult_ac)
  qed
  show "\<And>u. ((\<lambda>v. fst (norm_path z v)) has_real_derivative
      p^2 * N.Fa (fst (norm_path z u)) (snd (norm_path z u))) (at u)"
    "\<And>u. ((\<lambda>v. snd (norm_path z v)) has_real_derivative
      N.Fb (fst (norm_path z u)) (snd (norm_path z u))) (at u)"
    by (rule deriv)+
  have maplim: "((\<lambda>u. norm_map (q u)) \<longlongrightarrow> norm_map w) L"
    if "(q \<longlongrightarrow> w) L" for q w L
    by (intro tendsto_Pair tendsto_mult tendsto_const tendsto_fst[OF that] tendsto_snd[OF that])
  have bot: "filterlim (\<lambda>u. p * u) at_bot at_bot" and top: "filterlim (\<lambda>u. p * u) at_top at_top"
    using p by (auto intro!: filterlim_tendsto_pos_mult_at_bot filterlim_tendsto_pos_mult_at_top
      tendsto_const filterlim_ident)
  from maplim[OF filterlim_compose[OF lim(1) bot]] show "(norm_path z \<longlongrightarrow> norm_map s) at_bot" .
  from maplim[OF filterlim_compose[OF lim(2) top]] show "(norm_path z \<longlongrightarrow> norm_map t) at_top" .
  have Sstat: "S.Fa (e * fst w) (snd w) = 0" "S.Fb (e * fst w) (snd w) = 0"
    if "D.gradient_flow_field p w = 0" for w
    using that sign by (auto simp: D.gradient_flow_field_def D.Fa_def S.Fa_def D.Fb_def S.Fb_def
      planar_field.Fb_def wall_pder_smul zero_prod_def power2_eq_square algebra_simps)
  have statN: "N.gradient_flow_field (norm_map w) = 0"
    if w: "D.gradient_flow_field p w = 0" for w
    using Sstat[OF w] p wall_scale_field[OF p, of A "smul e B" "p*(e * fst w)" "snd w"]
    by (simp add: N.gradient_flow_field_def zero_prod_def mult.assoc)
  show "N.gradient_flow_field (norm_map s) = 0" "N.gradient_flow_field (norm_map t) = 0"
    by (rule statN[OF stat(1)], rule statN[OF stat(2)])
  have SD: "S.hessian_det (e * fst w) (snd w) = D.hessian_det p (fst w) (snd w)" for w
    using sign by (auto simp: S.hessian_det_def D.hessian_det_def wall_pder_smul power2_eq_square algebra_simps)
  have ND: "N.hessian_det (fst (norm_map w)) (snd w) = D.hessian_det p (fst w) (snd w)" for w
    using SD[of w] wall_scale_hessian[OF p, of A "smul e B" "p*(e * fst w)" "snd w"] p
    by (simp add: mult.assoc)
  show "N.hessian_det (fst (norm_map s)) (snd s) < 0"
    "N.hessian_det (fst (norm_map t)) (snd t) < 0"
    using ND det by simp_all
qed

lemma normalized_pair_endpoint_sides:
  fixes k k' :: real
  assumes pair: "degree10_complete_pair i p z s t" and sign: "e = 1 \<or> e = -1"
    and order: "snd s < snd t"
    and left: "0 < flow_coupling A (smul e B) (fst (norm_map s)) (snd s)"
    and right: "flow_coupling A (smul e B) (fst (norm_map t)) (snd t) < 0"
    and delta: "0 < d"
  defines "k \<equiv> saddle_slope (flow_diagonal_a A (snd s))
    (flow_coupling A (smul e B) (fst (norm_map s)) (snd s))
    (flow_diagonal_b A (smul e B) (fst (norm_map s)) (snd s)) (p^2)"
    and "k' \<equiv> saddle_slope (-flow_diagonal_a A (snd t))
    (-flow_coupling A (smul e B) (fst (norm_map t)) (snd t))
    (-flow_diagonal_b A (smul e B) (fst (norm_map t)) (snd t)) (p^2)"
  shows "eventually (\<lambda>u. \<bar>fst (norm_path z u)-fst (norm_map s)-k*(snd (norm_path z u)-snd s)\<bar>
      < d*\<bar>snd (norm_path z u)-snd s\<bar>) at_bot"
    and "eventually (\<lambda>u. \<bar>fst (norm_path z u)-fst (norm_map t)-k'*(snd (norm_path z u)-snd t)\<bar>
      < d*\<bar>snd (norm_path z u)-snd t\<bar>) at_top"
proof -
  let ?X = "\<lambda>u. fst (norm_path z u)"
  let ?Y = "\<lambda>u. snd (norm_path z u)"
  note norm = normalize_pair_data[OF pair sign]
  from pair have p: "0 < p" and all: "D.gradient.existence_ivl p 0 z = UNIV"
    and lim: "(D.gradient.flow p 0 z \<longlongrightarrow> s) at_bot" "(D.gradient.flow p 0 z \<longlongrightarrow> t) at_top"
    and stat: "D.gradient_flow_field p s = 0" "D.gradient_flow_field p t = 0"
    unfolding degree10_complete_pair_def by blast+
  have pn: "0 < p^2" using p by simp
  have st: "s \<noteq> t" using order by auto
  note nz = model.complete_connection_nonstationary[OF all lim st]
  have inj: "inj (\<lambda>w::real\<times>real. norm_map w)" using p sign
    by (auto simp: inj_on_def prod_eq_iff mult.assoc)
  have nots: "(?X u,?Y u) \<noteq> norm_map s" and nott: "(?X u,?Y u) \<noteq> norm_map t" for u
    using inj stat nz[of "p * u"] by (auto dest: injD)
  have bl: "((\<lambda>u. (?X (-u),?Y (-u))) \<longlongrightarrow> (fst (norm_map s),snd s)) at_top"
    using filterlim_compose[OF norm(3) filterlim_uminus_at_bot_at_top] by (simp add: comp_def)
  have top: "((\<lambda>u. (?X u,?Y u)) \<longlongrightarrow> (fst (norm_map t),snd t)) at_top"
    using norm(4) by simp
  have e1: "(1::real) = 1 \<or> (1::real) = -1" by simp
  have e2: "(-1::real) = 1 \<or> (-1::real) = -1" by simp
  have ds: "((\<lambda>v. ?X (-v)) has_real_derivative -(1::real)*p^2 * N.Fa (?X (-u)) (?Y (-u))) (at u)"
     "((\<lambda>v. ?Y (-v)) has_real_derivative -(1::real) * N.Fb (?X (-u)) (?Y (-u))) (at u)" for u
  proof -
    have neg: "((\<lambda>v::real. -v) has_real_derivative -1) (at u)" by (rule DERIV_minus[OF DERIV_ident])
    from DERIV_chain2[OF norm(1)[of "-u"] neg] DERIV_chain2[OF norm(2)[of "-u"] neg] show
      "((\<lambda>v. ?X (-v)) has_real_derivative -(1::real)*p^2 * N.Fa (?X (-u)) (?Y (-u))) (at u)"
      "((\<lambda>v. ?Y (-v)) has_real_derivative -(1::real) * N.Fb (?X (-u)) (?Y (-u))) (at u)" by simp_all
  qed
  have sts: "N.gradient_flow_field (fst (norm_map s),snd s) = 0" using norm(5) by simp
  have h1: "0 < (1::real) * flow_coupling A (smul e B) (fst (norm_map s)) (snd s)" using left by simp
  have lns: "(\<lambda>u. (?X (-u),?Y (-u))) u \<noteq> (fst (norm_map s),snd s)" for u
    using nots[of "-u"] by simp
  have slope_source: "eventually (\<lambda>u. \<bar>?X (-u)-fst (norm_map s)- k*(?Y (-u)-snd s)\<bar>
      < d*\<bar>?Y (-u)-snd s\<bar>) at_top"
  proof -
    have direction: "eventually (\<lambda>u. \<bar>?X (-u)-fst (norm_map s)-
        saddle_slope ((1::real) * flow_diagonal_a A (snd s))
        (1 * flow_coupling A (smul e B) (fst (norm_map s)) (snd s))
        (1 * flow_diagonal_b A (smul e B) (fst (norm_map s)) (snd s)) (p^2) * (?Y (-u)-snd s)\<bar>
        < d * \<bar>?Y (-u)-snd s\<bar>) at_top"
      by (rule normalized_saddle_direction[OF pn e1 delta sts norm(7) h1])
        (use ds bl lns in simp_all)
    then show ?thesis unfolding k_def by simp
  qed
  show "eventually (\<lambda>u. \<bar>?X u-fst (norm_map s)-k*(?Y u-snd s)\<bar> < d*\<bar>?Y u-snd s\<bar>) at_bot"
    using eventually_compose_filterlim[OF slope_source filterlim_uminus_at_top_at_bot] by simp
  have h2: "0 < (-1::real) * flow_coupling A (smul e B) (fst (norm_map t)) (snd t)" using right by simp
  have stt: "N.gradient_flow_field (fst (norm_map t),snd t) = 0" using norm(6) by simp
  have nt: "(?X u,?Y u) \<noteq> (fst (norm_map t),snd t)" for u using nott[of u] by simp
  have dt: "(?X has_real_derivative -(-1::real)*p^2 * N.Fa (?X u) (?Y u)) (at u)"
     "(?Y has_real_derivative -(-1::real) * N.Fb (?X u) (?Y u)) (at u)" for u
     using norm(1,2)[of u] by simp_all
  show "eventually (\<lambda>u. \<bar>?X u-fst (norm_map t)-k'*(?Y u-snd t)\<bar> < d*\<bar>?Y u-snd t\<bar>) at_top"
  proof -
    have direction: "eventually (\<lambda>u. \<bar>?X u-fst (norm_map t)-
        saddle_slope ((-1::real) * flow_diagonal_a A (snd t))
        (-1 * flow_coupling A (smul e B) (fst (norm_map t)) (snd t))
        (-1 * flow_diagonal_b A (smul e B) (fst (norm_map t)) (snd t)) (p^2) * (?Y u-snd t)\<bar>
        < d * \<bar>?Y u-snd t\<bar>) at_top"
      by (rule normalized_saddle_direction[OF pn e2 delta stt norm(8) h2])
        (use dt top nt in simp_all)
    then show ?thesis unfolding k'_def by simp
  qed
qed

lemma normalized_reference_speed:
  assumes p: "0 < p" and e: "e=1 \<or> e= -1"
    and a: "0 < e * D.Fa p (fst w) (snd w)"
    and b: "0 < D.Fb p (fst w) (snd w)"
  shows "0 < N.Fa (fst (norm_map w)) (snd w)" "0 < N.Fb (fst (norm_map w)) (snd w)"
proof -
  have a': "S.Fa (e * fst w) (snd w) = e * D.Fa p (fst w) (snd w)"
    by (simp add: S.Fa_def D.Fa_def algebra_simps)
  have b': "S.Fb (e * fst w) (snd w) = D.Fb p (fst w) (snd w)" using e
    by (auto simp: S.Fb_def D.Fb_def planar_field.Fb_def wall_pder_smul power2_eq_square algebra_simps)
  from wall_scale_field[OF p, of A "smul e B" "p * (e * fst w)" "snd w"] p a' a
  show "0 < N.Fa (fst (norm_map w)) (snd w)" by (simp add: mult.assoc)
  from wall_scale_field[OF p, of A "smul e B" "p * (e * fst w)" "snd w"] p b' b
  show "0 < N.Fb (fst (norm_map w)) (snd w)" by (simp add: mult.assoc zero_less_divide_iff)
qed

lemma normalized_pair_couplings:
  assumes pair: "degree10_complete_pair i p z s t" and sign: "e = 1 \<or> e = -1"
    and source: "fst s = 0" "0 < pev (pder (smul e B)) (snd s)"
    and target: "0 < pev A (snd t)" "0 < pev (smul e B) (snd t)" "0 < pev (pder A) (snd t)"
  shows "0 < flow_coupling A (smul e B) (fst (norm_map s)) (snd s)"
    "flow_coupling A (smul e B) (fst (norm_map t)) (snd t) < 0"
proof -
  show "0 < flow_coupling A (smul e B) (fst (norm_map s)) (snd s)"
    using source by (simp add: flow_coupling_def)
  let ?x = "fst (norm_map t)"
  let ?y = "snd t"
  from normalize_pair_data(6)[OF pair sign] have a: "N.Fa ?x ?y = 0" and b: "N.Fb ?x ?y = 0"
    by (simp_all add: N.gradient_flow_field_def zero_prod_def)
  from a have ax: "pev (smul e B) ?y = ?x * pev A ?y" unfolding N.Fa_def by linarith
  from target(2) have "0 < ?x * pev A ?y" unfolding ax .
  then have x: "0 < ?x" by (rule zero_less_mult_pos2[OF _ target(1)])
  have "?x * (2 * pev (pder (smul e B)) ?y - ?x * pev (pder A) ?y) = 0"
    using b by (simp add: N.Fb_def power2_eq_square algebra_simps)
  with less_imp_neq[OF x, symmetric] have null: "2 * pev (pder (smul e B)) ?y = ?x * pev (pder A) ?y"
    by (simp only: mult_eq_0_iff eq_iff_diff_eq_0[symmetric]) blast
  have "flow_coupling A (smul e B) ?x ?y = -(?x * pev (pder A) ?y)"
    unfolding flow_coupling_def using null by (simp add: algebra_simps)
  then show "flow_coupling A (smul e B) ?x ?y < 0"
    using mult_pos_pos[OF x target(3)] by simp
qed

end

end
