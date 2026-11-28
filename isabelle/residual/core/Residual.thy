theory Residual
  imports Spong_Uphill.Continuation
begin

section \<open>A contracting residual bound\<close>

text \<open>The independent variable is a normalized graph coordinate. All
  derivative comparisons below are made in physical time, so no inverse
  trajectory or additional existence hypothesis for the scalar graph equation
  is needed. The primitive of the squared defect supplies the energy budget.\<close>

lemma residual_decay:
  fixes x :: real
  assumes x: "0 \<le> x"
  shows "exp (-x) \<le> inverse ((1+x/8)^8)"
proof -
  have e: "1+x/8 \<le> exp (x/8)" by (rule exp_ge_add_one_self)
  have p: "0 < 1+x/8" using x by linarith
  have "(1+x/8)^8 \<le> (exp (x/8))^8"
    by (rule power_mono[OF e less_imp_le[OF p]])
  also have "\<dots> = exp x"
    by (simp add: exp_of_nat_mult [symmetric])
  finally show ?thesis using p
    by (simp add: exp_minus inverse_le_iff_le)
qed

lemma residual_energy_strict:
  fixes e k d D lam lo K :: real
  assumes lam: "0 < lam" and lo: "0 < lo" and K: "inverse (lam * lo^2) < K"
    and k: "k \<le> -lam" and d: "d^2 \<le> D^2 / lo^2" and e: "0 < e^2"
  shows "2*e*(k*e+d) < -lam*e^2 + K*D^2"
proof -
  have k0: "k*e^2 \<le> -lam*e^2"
    by (rule mult_right_mono[OF k]) simp
  show ?thesis
  proof (cases "D = 0")
    case True
    with d have "d = 0" by simp
    with True k0 mult_pos_pos[OF lam e] show ?thesis
      unfolding power2_eq_square by (simp add: algebra_simps; linarith)
  next
    case False
    have young: "2*e*d \<le> lam*e^2 + d^2/lam"
    proof -
      have "0 \<le> (lam*e - d)^2" by simp
      then have "2*e*d*lam \<le> (lam*e^2)*lam + d^2"
        by (simp only: power2_eq_square algebra_simps; linarith)
      with lam show ?thesis by (simp add: field_simps algebra_simps)
    qed
    have "d^2/lam \<le> (D^2/lo^2)/lam"
      by (rule divide_right_mono[OF d less_imp_le[OF lam]])
    also have "\<dots> < K * D^2"
      using mult_strict_right_mono[OF K, of "D^2"] False
      by (simp add: divide_inverse algebra_simps)
    finally show ?thesis using young k0
      unfolding power2_eq_square by (simp add: algebra_simps; linarith)
  qed
qed

theorem residual_frame_reaches:
  fixes x e v de defect energy :: "real \<Rightarrow> real"
  assumes width: "l < u" and lam: "0 < lam" and lo: "0 < lo"
    and speed: "0 < speed" and K: "inverse (lam * lo^2) < K"
    and radii: "0 < e0" "0 \<le> e1" "0 < R"
    and initial: "x t0 = l" "\<bar>e t0\<bar> \<le> e0"
    and derivatives: "\<And>t. t0 \<le> t \<Longrightarrow> (x has_real_derivative v t) (at t)"
      "\<And>t. t0 \<le> t \<Longrightarrow> (e has_real_derivative de t) (at t)"
    and primitive: "\<And>s. (energy has_real_derivative (defect s)^2) (at s)"
    and field: "\<And>t. t0 \<le> t \<Longrightarrow> l \<le> x t \<Longrightarrow> x t \<le> u \<Longrightarrow> \<bar>e t\<bar> \<le> R \<Longrightarrow>
       v t \<ge> speed \<and> (\<exists>k d. k \<le> -lam \<and> d^2 \<le> (defect (x t))^2 / lo^2 \<and>
         de t = v t * (k*e t+d))"
    and tube: "e0^2 + K*(energy u-energy l) < R^2"
    and exit: "e0^2 * inverse ((1+lam*(u-l)/8)^8) + K*(energy u-energy l) \<le> e1^2"
  shows "\<exists>T\<ge>t0. x T = u \<and> \<bar>e T\<bar> \<le> e1"
proof -
  have Kpos: "0 < K" using lam lo K by (intro order.strict_trans[OF _ K]) simp
  have cx: "isCont x t" if "t0 \<le> t" for t using derivatives(1)[OF that] by (rule DERIV_isCont)
  have mono: "energy p \<le> energy q" if "p \<le> q" for p q
  proof (rule DERIV_nonneg_imp_nondecreasing[OF that])
    fix s assume "p \<le> s" "s \<le> q"
    show "\<exists>d. (energy has_real_derivative d) (at s) \<and> 0 \<le> d"
      by (rule exI[of _ "(defect s)^2"], simp add: primitive)
  qed
  let ?p = "\<lambda>s. exp (-lam*(s-l))*e0^2"
  let ?B = "\<lambda>s. ?p s + K*(energy s-energy l)"
  have between: "0 \<le> energy s-energy l" "0 < ?p s" "?B s < R^2"
    if s: "l \<le> s" "s \<le> u" for s
  proof -
    show "0 \<le> energy s-energy l" using mono[OF s(1)] by simp
    show "0 < ?p s" using radii(1) by simp
    have "exp (-lam*(s-l)) \<le> exp 0" using lam s by simp
    then have p: "?p s \<le> e0^2"
      using mult_right_mono[of "exp (-lam*(s-l))" "exp 0" "e0^2"] by simp
    have "K*(energy s-energy l) \<le> K*(energy u-energy l)"
      by (intro mult_left_mono) (use mono[OF s(2)] Kpos in auto)
    with p tube show "?B s < R^2" by linarith
  qed
  let ?f = "\<lambda>t. e t^2 - ?B (x t)"
  let ?g = "\<lambda>t. l - x t"
  let ?f' = "\<lambda>t. 2*e t*de t + (lam * ?p (x t) - K * (defect (x t))^2) * v t"
  have df: "(?f has_real_derivative ?f' t) (at t)" if "t0 \<le> t" for t
  proof -
    note dx = derivatives(1)[OF that]
    note de = derivatives(2)[OF that]
    have h: "((\<lambda>t. -lam*(x t-l)) has_real_derivative -lam*v t) (at t)"
      using DERIV_cmult[OF DERIV_diff[OF dx DERIV_const[of l]], of "-lam"] by simp
    have p: "((\<lambda>t. ?p (x t)) has_real_derivative (-lam*v t)*?p (x t)) (at t)"
      using DERIV_mult[OF DERIV_chain2[OF DERIV_exp h] DERIV_const[of "e0^2"]] by (simp add: algebra_simps)
    have q: "((\<lambda>t. energy (x t)) has_real_derivative (defect (x t))^2*v t) (at t)"
      using DERIV_chain'[OF dx primitive[of "x t"]] by (simp add: mult.commute)
    have v: "((\<lambda>t. K*(energy (x t)-energy l)) has_real_derivative K*((defect (x t))^2*v t)) (at t)"
      using DERIV_cmult[OF DERIV_diff[OF q DERIV_const[of "energy l"]], of K] by simp
    have es: "((\<lambda>t. e t*e t) has_real_derivative de t*e t + e t*de t) (at t)"
      using DERIV_mult[OF de de] by (simp add: mult.commute)
    show ?thesis using DERIV_diff[OF es DERIV_add[OF p v]]
      by (simp add: power2_eq_square algebra_simps)
  qed
  have dg: "(?g has_real_derivative -v t) (at t)" if "t0 \<le> t" for t
    using derivatives(1)[OF that] by (auto intro!: derivative_eq_intros)
  have before: "l \<le> x T" "e T^2 \<le> ?B (x T)"
    if T: "t0 \<le> T" and no: "\<And>t. t0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> x t \<le> u" for T
  proof -
    let ?F = "\<lambda>j t. if j = True then ?f t else ?g t"
    let ?D = "\<lambda>j t. if j = True then ?f' t else -v t"
    have b: "?F j T \<le> 0" for j :: bool
    proof (rule barriers[where J=UNIV and \<phi>="?F" and \<phi>'="?D" and ?t0.0=t0 and T=T, OF _ _ _ _ _ T order_refl])
      show "finite (UNIV :: bool set)" by simp
    next
      fix j t assume j: "j \<in> (UNIV :: bool set)" and t: "t0 \<le> t" "t \<le> T"
      show "(?F j has_real_derivative ?D j t) (at t)" using df[OF t(1)] dg[OF t(1)] by (cases j) simp_all
    next
      fix j assume j: "j \<in> (UNIV :: bool set)"
      have "e t0^2 \<le> e0^2" using initial(2) radii(1) by (simp add: power2_le_iff_abs_le)
      then show "?F j t0 \<le> 0" using initial(1) by (cases j) simp_all
    next
      fix j t assume j: "j \<in> (UNIV :: bool set)" and t: "t0 \<le> t" "t < T"
        and z: "?F j t = 0" and sides: "\<And>i. i \<in> UNIV \<Longrightarrow> ?F i t \<le> 0"
      have l: "l \<le> x t" and f: "e t^2 \<le> ?B (x t)" using sides[of False] sides[of True] by simp_all
      have s: "x t \<le> u" by (rule no) (use t in auto)
      have sq: "e t^2 \<le> R^2" using f between(3)[OF l s] by linarith
      have er: "\<bar>e t\<bar> \<le> R" using sq radii(3)
        by (simp only: power2_le_iff_abs_le less_imp_le)
      from field[OF t(1) l s er] obtain k d where v: "speed \<le> v t"
        and k: "k \<le> -lam" and d: "d^2 \<le> (defect (x t))^2 / lo^2" and de: "de t = v t * (k*e t+d)" by blast
      have vpos: "0 < v t" using speed v by linarith
      show "?D j t < 0"
      proof (cases j)
        case False
        then show ?thesis using vpos by simp
      next
        case True
        with z have eq: "e t^2 = ?B (x t)" by simp
        have pos: "0 < e t^2"
          using eq between(1,2)[OF l s] mult_nonneg_nonneg[OF less_imp_le[OF Kpos] between(1)[OF l s]]
          by linarith
        have E: "2*e t*(k*e t+d) < -lam*(e t)^2 + K*(defect (x t))^2"
          by (rule residual_energy_strict[OF lam lo K k d pos])
        have "lam * ?p (x t) \<le> lam * (e t)^2"
          using eq between(1)[OF l s] lam Kpos by (intro mult_left_mono) auto
        with E have "2*e t*(k*e t+d) + (lam * ?p (x t) - K * (defect (x t))^2) < 0"
          by linarith
        from mult_neg_pos[OF this vpos] True show ?thesis
          by (simp add: de algebra_simps)
      qed
    qed simp
    show "l \<le> x T" and "e T^2 \<le> ?B (x T)" using b[of False] b[of True] by simp_all
  qed
  have "\<exists>T\<ge>t0. u \<le> x T"
  proof (rule ccontr)
    assume not: "\<not> ?thesis"
    have up: "x t \<le> u" if "t0 \<le> t" for t using not that by auto
    have v: "speed \<le> v t" if "t0 \<le> t" for t
    proof -
      have l: "l \<le> x t" and f: "e t^2 \<le> ?B (x t)" using before[OF that] up by blast+
      have sq: "e t^2 \<le> R^2" using f between(3)[OF l up[OF that]] by linarith
      have er: "\<bar>e t\<bar> \<le> R" using sq radii(3)
        by (simp only: power2_le_iff_abs_le less_imp_le)
      from field[OF that l up[OF that] er] show ?thesis by blast
    qed
    let ?T = "t0+(u-l)/speed"
    have T: "t0 \<le> ?T" using speed width by (simp add: divide_nonneg_pos)
    have "speed*?T-x ?T \<le> speed*t0-x t0"
    proof (rule DERIV_nonpos_imp_nonincreasing[OF T])
      fix t assume t: "t0 \<le> t" "t \<le> ?T"
      have "((\<lambda>t. speed*t-x t) has_real_derivative speed-v t) (at t)"
        using derivatives(1)[OF t(1)] by (auto intro!: derivative_eq_intros)
      with v[OF t(1)] show "\<exists>y. ((\<lambda>t. speed*t-x t) has_real_derivative y) (at t) \<and> y \<le> 0" by auto
    qed
    then have "u \<le> x ?T" using initial(1) speed by (simp add: distrib_left; linarith)
    with T not show False by blast
  qed
  then obtain t where t: "t0 \<le> t" "u \<le> x t" by blast
  have cont: "\<And>s. t0 \<le> s \<Longrightarrow> s \<le> t \<Longrightarrow> isCont x s" by (rule cx)
  have start: "x t0 \<le> u" using initial(1) width by simp
  obtain T where T: "t0 \<le> T" "x T = u"
    and no: "\<And>s. t0 \<le> s \<Longrightarrow> s \<le> T \<Longrightarrow> x s \<le> u"
    using first_hit[OF cont t(1) start t(2)] by blast
  have E: "e T^2 \<le> ?B u" using before(2)[OF T(1) no] T(2) by simp
  have pos: "0 \<le> lam*(u-l)" using lam width by simp
  have "?p u \<le> e0^2 * inverse ((1+lam*(u-l)/8)^8)"
    using mult_right_mono[OF residual_decay[OF pos], of "e0^2"] by (simp add: mult.commute algebra_simps)
  with E exit have "e T^2 \<le> e1^2" by linarith
  then have "\<bar>e T\<bar> \<le> e1" using radii by (simp add: power2_le_iff_abs_le)
  with T show ?thesis by blast
qed

end
