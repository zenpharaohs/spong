theory Pocket3_D10_Mixed_Quadrant
  imports "Spong_Residual_Replay.Wall_Parameter"
begin

lemma derivative_positive_on_quadrant:
  fixes f :: "real \<times> real \<Rightarrow> real"
  assumes f0: "f 0 = 0" and a: "0 < a" and b: "0 < b"
    and der: "(f has_derivative (\<lambda>z. a * fst z + b * snd z)) (at 0)"
  obtains d where "0 < d"
    "\<And>z. z \<noteq> 0 \<Longrightarrow> norm z < d \<Longrightarrow> 0 \<le> fst z \<Longrightarrow> 0 \<le> snd z \<Longrightarrow> 0 < f z"
proof -
  let ?c = "min a b / 2"
  let ?L = "\<lambda>z::real \<times> real. a * fst z + b * snd z"
  have c: "0 < ?c" using a b by simp
  from der have "((\<lambda>z. norm (f z - ?L z) / norm z) \<midarrow>0\<rightarrow> 0)"
    unfolding has_derivative_at using f0 by simp
  from LIM_D[OF this c] obtain d where d: "0 < d"
    "\<And>z. z \<noteq> 0 \<Longrightarrow> norm z < d \<Longrightarrow> norm (norm (f z - ?L z) / norm z - 0) < ?c"
    by (auto simp: dist_norm)
  have "0 < f z" if z: "z \<noteq> 0" "norm z < d" "0 \<le> fst z" "0 \<le> snd z" for z
  proof -
    have n: "0 < norm z" using z(1) by simp
    have e: "norm (f z - ?L z) < ?c * norm z"
      using d(2)[OF z(1,2)] n by (simp add: norm_divide abs_of_pos divide_less_eq min_def)
    have q: "norm z \<le> fst z + snd z"
      using norm_Pair_le[of "fst z" "snd z"] z(3,4) by (simp add: real_norm_def)
    have ca: "?c \<le> a" and cb: "?c \<le> b" using a b by (simp_all add: min_def)
    have cL: "?c * norm z \<le> ?L z"
      using mult_left_mono[OF q less_imp_le[OF c]]
        mult_right_mono[OF ca z(3)] mult_right_mono[OF cb z(4)]
      by (simp add: algebra_simps; linarith)
    have "- (f z - ?L z) \<le> norm (f z - ?L z)" by (simp add: real_norm_def)
    with e cL show ?thesis by linarith
  qed
  with d(1) show thesis by (rule that)
qed

context model
begin

lemma saddle_cannot_approach_mixed_quadrant:
  fixes a b :: "real \<Rightarrow> real"
  assumes orb: "orbit_on UNIV a b"
    and lim: "((\<lambda>v. (a v,b v)) \<longlongrightarrow> (x,t)) at_top"
    and moving: "\<And>v. (a v,b v) \<noteq> (x,t)"
    and stat: "gradient_flow_field (x,t) = 0"
    and saddle: "hessian_det x t < 0"
    and data: "0 < x" "0 < pev pA t" "0 < pev (pder pA) t"
    and mixed: "eventually (\<lambda>v. a v \<le> x \<and> t \<le> b v) at_top"
  shows False
proof -
  let ?A = "2 * pev pA t"
  let ?K = "x * pev (pder pA) t"
  let ?D = "2*x*pev (pder (pder pB)) t - x^2 * pev (pder (pder pA)) t"
  have A: "0 < ?A" and K: "0 < ?K" using data by simp_all
  have bn: "2 * pev (pder pB) t = x * pev (pder pA) t"
  proof -
    have "x * (2 * pev (pder pB) t - x * pev (pder pA) t) = 0"
      using stat by (simp add: gradient_flow_field_def Fb_def zero_prod_def power2_eq_square algebra_simps)
    with data(1) show ?thesis by simp
  qed
  have det: "0 < ?A * ?D + ?K^2"
    using saddle unfolding hessian_det_def
    by (simp add: bn power2_eq_square algebra_simps; linarith)
  obtain c where c: "0 < c" "0 < - ?A + c * ?K" "0 < ?K + c * ?D"
  proof (cases "0 \<le> ?D")
    case True
    let ?c = "?A / ?K + 1"
    have c: "0 < ?c" by (intro add_pos_pos divide_pos_pos A K) simp
    have "- ?A + ?c * ?K = ?K" using data(1,3) by (simp add: algebra_simps)
    with True A K c show thesis
      by (intro that[of ?c]) (auto intro!: add_pos_nonneg mult_nonneg_nonneg)
  next
    case False
    have d: "0 < - ?D" using False by simp
    have eq: "?A / ?K * (- ?D) = (?A * (- ?D)) / ?K"
      by (simp add: divide_inverse mult_ac)
    have "?A * (- ?D) < ?K*?K" using det by (simp add: power2_eq_square algebra_simps; linarith)
    then have "(?A * (- ?D)) / ?K < ?K" by (simp only: pos_divide_less_eq[OF K])
    then have order: "?A / ?K < ?K / (- ?D)" by (simp only: pos_less_divide_eq[OF d] eq)
    let ?c = "(?A / ?K + ?K / (- ?D))/2"
    have mid_l: "l < (l+h)/2" if "l < h" for l h :: real using that by (simp add: pos_less_divide_eq pos_divide_less_eq; linarith)
    have mid_h: "(l+h)/2 < h" if "l < h" for l h :: real using that by (simp add: pos_less_divide_eq pos_divide_less_eq; linarith)
    note lower = mid_l[OF order]
    note upper = mid_h[OF order]
    have "0 < ?A / ?K" by (rule divide_pos_pos[OF A K])
    from this lower have cp: "0 < ?c" by (rule less_trans)
    from lower have a: "?A < ?c*?K" by (simp only: pos_divide_less_eq[OF K])
    from upper have k: "- (?c * ?D) < ?K" by (simp only: pos_less_divide_eq[OF d] mult_minus_right)
    have fa: "0 < -l + h" if "l < h" for l h :: real using that by linarith
    have ga: "0 < l+h" if "-h < l" for l h :: real using that by linarith
    have a': "0 < - ?A + ?c*?K" by (rule fa[OF a])
    have k': "0 < ?K + ?c*?D" by (rule ga[OF k])
    show thesis by (rule that[OF cp a' k'])

  qed
  let ?P = "\<lambda>y::real \<times> real. (x-fst y,t+snd y)"
  let ?H = "\<lambda>y::real \<times> real. - fst y + c * snd y"
  let ?f = "\<lambda>y. ?H (gradient_flow_field (?P y))"
  let ?u = "\<lambda>v. x - a v"
  let ?v = "\<lambda>v. b v - t"
  let ?W = "\<lambda>v. ?u v + c * ?v v"
  have f0: "?f 0 = 0" using stat by simp
  have dP: "(?P has_derivative (\<lambda>y. (-fst y, snd y))) (at 0)"
    by (auto intro!: derivative_eq_intros)
  have atP: "?P 0 = (x,t)" by simp
  have dG: "(gradient_flow_field has_derivative gradient_flow_derivative (x,t)) (at (?P 0))"
    by (simp add: atP gradient_flow_has_derivative)
  have dH: "(?H has_derivative ?H) (at q)" for q
    by (auto intro!: derivative_eq_intros)
  have matrix: "?H (gradient_flow_derivative (x,t) (-fst y,snd y)) =
      (- ?A + c*?K) * fst y + (?K+c*?D) * snd y" for y
    unfolding gradient_flow_derivative_def using bn by (simp add: power2_eq_square algebra_simps)
  from has_derivative_compose[OF has_derivative_compose[OF dP dG] dH]
  have df: "(?f has_derivative (\<lambda>y. (- ?A+c*?K) * fst y + (?K+c*?D) * snd y)) (at 0)"
    by (simp only: comp_def matrix)
  from derivative_positive_on_quadrant[OF f0 c(2,3) df] obtain d where d:
    "0 < d" "\<And>y. y \<noteq> 0 \<Longrightarrow> norm y < d \<Longrightarrow> 0 \<le> fst y \<Longrightarrow> 0 \<le> snd y \<Longrightarrow> 0 < ?f y" by blast
  have al: "(a \<longlongrightarrow> x) at_top" and bl: "(b \<longlongrightarrow> t) at_top"
    using tendsto_fst[OF lim] tendsto_snd[OF lim] by simp_all
  have u0: "(?u \<longlongrightarrow> 0) at_top"
    using tendsto_diff[OF tendsto_const[of x] al] by simp
  have v0: "(?v \<longlongrightarrow> 0) at_top"
    using tendsto_diff[OF bl tendsto_const[of t]] by simp
  have uv: "((\<lambda>w. (?u w,?v w)) \<longlongrightarrow> (0,0)) at_top"
    by (rule tendsto_Pair[OF u0 v0])
  have small: "eventually (\<lambda>w. norm (?u w, ?v w) < d) at_top"
    by (rule order_tendstoD(2)[OF tendsto_norm[OF uv]]) (simp add: d(1))
  have Wlim: "(?W \<longlongrightarrow> 0) at_top"
    using tendsto_add[OF u0 tendsto_mult[OF tendsto_const[of c] v0]] by simp
  from small mixed obtain S where S:
    "\<And>w. S \<le> w \<Longrightarrow> norm (?u w,?v w) < d \<and> a w \<le> x \<and> t \<le> b w"
    unfolding eventually_at_top_linorder by (metis max.bounded_iff)
  have reach: "\<exists>D. (?W has_real_derivative D) (at w) \<and> 0 < D" if "S \<le> w" for w
  proof -
    from S[OF that] moving[of w] have "0 < ?f (?u w,?v w)"
      by (intro d(2)) (auto simp: zero_prod_def)
    moreover from orb have da: "(a has_real_derivative Fa (a w) (b w)) (at w)"
      and db: "(b has_real_derivative Fb (a w) (b w)) (at w)"
      by (simp_all add: orbit_on_def Fa_def Fb_def)
    have "(?W has_real_derivative ?f (?u w,?v w)) (at w)"
      using DERIV_add[OF DERIV_diff[OF DERIV_const da] DERIV_cmult[OF DERIV_diff[OF db DERIV_const], of c]]
      by (simp add: gradient_flow_field_def)
    ultimately show ?thesis by blast
  qed
  have strict: "?W S < ?W (S+1)"
    by (rule DERIV_pos_imp_increasing) (use reach in auto)
  have max: "?W (S+1) \<le> 0"
  proof (rule tendsto_le[OF _ Wlim tendsto_const])
    show "eventually (\<lambda>w. ?W (S+1) \<le> ?W w) at_top"
    proof (rule eventually_at_top_linorderI[of "S+1"])
      fix w assume "S+1 \<le> w"
      then show "?W (S+1) \<le> ?W w"
      proof (rule DERIV_nonneg_imp_nondecreasing)
        fix u assume "S+1 \<le> u" "u \<le> w"
        then have "S \<le> u" by simp
        from reach[OF this] show "\<exists>D. (?W has_real_derivative D) (at u) \<and> 0 \<le> D"
          by (meson less_imp_le)
      qed
    qed
  qed simp
  have "0 \<le> x-a S" and "0 \<le> b S-t" using S[of S] by simp_all
  from add_nonneg_nonneg[OF this(1) mult_nonneg_nonneg[OF less_imp_le[OF c(1)] this(2)]]
    strict max show False by linarith
qed

end

end
