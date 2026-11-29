theory Pocket3_D10_Saddle_Direction
  imports "Spong_Residual_Replay.Wall_Identity"
    "Spong_Residual_Replay.Wall_Parameter"
begin

lemma positive_saddle_slope:
  fixes m f h c :: real
  assumes m: "0 < m" and h: "0 < h" and det: "f * c < h^2"
  obtains k where "0 < k" "h * k^2+c * k = m*(f * k+h)"
    "0 < h * k+c" "m * f-h * k < 0" "0 < f * k+h"
proof -
  define v where "v = c-m * f"
  define s where "s = sqrt (v^2+4 * m * h^2)"
  define k where "k = (s-v)/(2 * h)"
  have p: "0 < 4 * m * h^2" using m h by (intro mult_pos_pos zero_less_power) auto
  have d: "0 \<le> v^2+4 * m * h^2" by (intro add_nonneg_nonneg zero_le_power2 less_imp_le[OF p])
  have s2: "s^2 = v^2+4 * m * h^2" unfolding s_def by (rule real_sqrt_pow2[OF d])
  have sn: "0 \<le> s" unfolding s_def using d by simp
  have sv: "v < s"
  proof (rule ccontr)
    assume "\<not> v < s"
    then have "s \<le> v" by simp
    from power_mono[OF this sn, of 2] p s2 show False by linarith
  qed
  have hh: "0 < 2 * h" using h by simp
  have pos: "0 < k" unfolding k_def by (rule divide_pos_pos[OF _ hh]) (use sv in simp)
  have "k*(2 * h) = s-v"
    by (rule nonzero_eq_divide_eq[OF less_imp_neq[OF hh, symmetric], THEN iffD1, OF k_def])
  then have k_eq: "(2 * h)*k = s-v" by (simp only: mult.commute)
  have B: "(2 * h * k+v)^2 = v^2+4 * m * h^2" using k_eq s2 by simp
  have id: "(2 * h * k+v)^2 - (v^2+4 * m * h^2) = (4 * h)*(h * k^2+v * k-m * h)"
    by (simp add: power2_eq_square algebra_simps)
  from B have "(4 * h)*(h * k^2+v * k-m * h) = 0" using id by linarith
  then have "h * k^2+v * k = m * h" using h by simp
  then have root: "h * k^2+c * k = m*(f * k+h)" unfolding v_def by (simp add: algebra_simps)
  let ?l = "h * k+c"
  let ?n = "m * f-h * k"
  have k: "0 < k" using pos .
  have rel: "k*(?l-m * f) = m * h" using root
    by (simp add: power2_eq_square algebra_simps)
  have mh: "0 < m * h" by (rule mult_pos_pos[OF m h])
  have lm: "m * f < ?l"
  proof -
    from rel mh have "0 < k*(?l-m * f)" by simp
    from zero_less_mult_pos[OF this k] show ?thesis by simp
  qed
  have hn: "?n < m * f" using h k by simp
  have prod: "?l * ?n = m*(f * c-h^2)"
  proof -
    have "h * k*(?l-m * f) = h*(m * h)" using rel by (simp add: mult.assoc)
    then show ?thesis by (simp add: power2_eq_square algebra_simps)
  qed
  have pr: "?l * ?n < 0" using prod m det by (simp add: mult_less_0_iff)
  have l: "0 < ?l" and n: "?n < 0" using pr lm hn by (auto simp: mult_less_0_iff)
  have "m*(f * k+h) = k*?l" using root
    by (simp add: power2_eq_square algebra_simps)
  then have "0 < m*(f * k+h)" using k l by simp
  from k root l n zero_less_mult_pos[OF this m] show thesis by (rule that)
qed

lemma positive_saddle_slope_unique:
  fixes m f h c k l :: real
  assumes m: "0 < m" and h: "0 < h" and k: "0 < k" and l: "0 < l"
    and roots: "h * k^2+c * k = m*(f * k+h)" "h * l^2+c * l = m*(f * l+h)"
  shows "k=l"
proof -
  have fact: "(k-l)*(h * k * l+m * h) = 0"
    using arg_cong[OF roots(1), of "\<lambda>x. l * x"] arg_cong[OF roots(2), of "\<lambda>x. k * x"]
    by (simp add: algebra_simps power2_eq_square)
  have "0 < h * k * l+m * h" by (intro add_pos_pos mult_pos_pos h k l m)
  with fact show ?thesis by simp
qed

definition saddle_slope :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "saddle_slope f h c m = (THE k. 0 < k \<and> h * k^2+c * k = m*(f * k+h))"

lemma saddle_slope_spec:
  assumes "0 < m" "0 < h" "f * c < h^2"
  shows "0 < saddle_slope f h c m"
    "h*(saddle_slope f h c m)^2+c * saddle_slope f h c m = m*(f * saddle_slope f h c m+h)"
    "0 < h * saddle_slope f h c m+c" "m * f-h * saddle_slope f h c m < 0"
    "0 < f * saddle_slope f h c m+h"
proof -
  from positive_saddle_slope[OF assms] obtain k where k: "0 < k" "h * k^2+c * k = m*(f * k+h)"
    "0 < h * k+c" "m * f-h * k < 0" "0 < f * k+h" by blast
  have "saddle_slope f h c m = k" unfolding saddle_slope_def
    by (rule the_equality) (use k positive_saddle_slope_unique[OF assms(1,2)] in blast)+
  with k show "0 < saddle_slope f h c m"
    "h*(saddle_slope f h c m)^2+c * saddle_slope f h c m = m*(f * saddle_slope f h c m+h)"
    "0 < h * saddle_slope f h c m+c" "m * f-h * saddle_slope f h c m < 0"
    "0 < f * saddle_slope f h c m+h" by simp_all
qed

lemma saddle_slope_increasing:
  assumes "0 < m" "m < n" "0 < h" "f * c < h^2"
  shows "saddle_slope f h c m < saddle_slope f h c n"
proof -
  have n: "0 < n" by (rule less_trans[OF assms(1,2)])
  note m = saddle_slope_spec[OF assms(1,3,4)]
  note n' = saddle_slope_spec[OF n assms(3,4)]
  show ?thesis by (rule wall_positive_eigenslope_order[OF assms(3,3,1,2) m(1) n'(1) m(5) m(2) n'(2)])
qed

text \<open>In stable and unstable eigencoordinates, a nonstationary orbit tending
  to a planar saddle must eventually lie in every stable cone. The argument
  uses the linearization remainder and a scalar barrier.\<close>

lemma stable_cone_from_remainder:
  fixes u v du dv :: "real \<Rightarrow> real"
  assumes alpha: "0 < a" and beta: "0 < b" and e: "0 < e"
    and der: "\<And>t. (u has_real_derivative du t) (at t)"
      "\<And>t. (v has_real_derivative dv t) (at t)"
    and moving: "\<And>t. u t \<noteq> 0 \<or> v t \<noteq> 0"
    and limit: "(v \<longlongrightarrow> 0) at_top"
    and small: "\<And>c. 0 < c \<Longrightarrow> eventually (\<lambda>t.
      \<bar>du t + a * u t\<bar> \<le> c * (\<bar>u t\<bar> + \<bar>v t\<bar>) \<and>
      \<bar>dv t - b * v t\<bar> \<le> c * (\<bar>u t\<bar> + \<bar>v t\<bar>)) at_top"
  shows "eventually (\<lambda>t. \<bar>v t\<bar> < e * \<bar>u t\<bar>) at_top"
proof -
  let ?scale = "(1 + 1/e) * (1+e)"
  define c where "c = b / (2 * ?scale)"
  let ?W = "\<lambda>t. e^2 * (u t)^2 - (v t)^2"
  let ?W' = "\<lambda>t. 2 * (e^2 * (u t * du t) - v t * dv t)"
  have sum1: "0 < 1 + 1/e" using e by (intro add_pos_pos) simp_all
  have sum2: "0 < 1+e" using e by simp
  have sc: "0 < ?scale" by (rule mult_pos_pos[OF sum1 sum2])
  have c: "0 < c" unfolding c_def by (rule divide_pos_pos[OF beta mult_pos_pos[OF _ sc]]) simp
  from small[OF c] obtain S where
    S: "\<And>t. S \<le> t \<Longrightarrow>
      \<bar>du t + a * u t\<bar> \<le> c * (\<bar>u t\<bar> + \<bar>v t\<bar>) \<and>
      \<bar>dv t - b * v t\<bar> \<le> c * (\<bar>u t\<bar> + \<bar>v t\<bar>)"
    unfolding eventually_at_top_linorder by blast
  have Wder: "(?W has_real_derivative ?W' t) (at t)" for t
    using DERIV_diff[OF DERIV_cmult[OF DERIV_power[OF der(1), of 2], of "e^2"]
      DERIV_power[OF der(2), of 2], of t]
    by (simp add: algebra_simps)
  have Vder: "((\<lambda>t. (v t)^2) has_real_derivative 2 * v t * dv t) (at t)" for t
    using DERIV_power[OF der(2)[of t], of 2] by (simp add: mult_ac)
  have exterior: "?W' t < 0 \<and> 0 < v t * dv t \<and> 0 < (v t)^2"
    if t: "S \<le> t" and W: "?W t \<le> 0" for t
  proof -
    let ?u = "\<bar>u t\<bar>"
    let ?v = "\<bar>v t\<bar>"
    have "(e * ?u)^2 \<le> (v t)^2" using W by (simp add: power_mult_distrib)
    then have eo: "e * ?u \<le> ?v" using e
      by (simp add: abs_le_square_iff[symmetric] abs_mult)
    have vp: "0 < ?v" using moving[of t] e eo by (cases "v t = 0"; simp_all add: mult_le_0_iff)
    have uv: "?u \<le> ?v / e" using eo e by (simp add: le_divide_eq mult.commute)
    have uvsum: "?u + ?v \<le> (1 + 1/e) * ?v"
      using uv e by (simp add: algebra_simps divide_inverse)
    have evsum: "?v + e^2 * ?u \<le> (1+e) * ?v"
      using mult_left_mono[OF eo less_imp_le[OF e]]
      by (simp add: power2_eq_square algebra_simps)
    from S[OF t] have eu: "\<bar>du t + a * u t\<bar> \<le> c * (?u + ?v)"
      and ev: "\<bar>dv t - b * v t\<bar> \<le> c * (?u + ?v)" by blast+
    have errU: "\<bar>u t * (du t + a * u t)\<bar> \<le> ?u * (c * (?u + ?v))"
      unfolding abs_mult by (rule mult_left_mono[OF eu abs_ge_zero])
    have errV: "\<bar>v t * (dv t - b * v t)\<bar> \<le> ?v * (c * (?u + ?v))"
      unfolding abs_mult by (rule mult_left_mono[OF ev abs_ge_zero])
    have UU: "u t * du t \<le> ?u * (c * (?u + ?v))"
      using order_trans[OF abs_ge_self errU] mult_nonneg_nonneg[OF less_imp_le[OF alpha] zero_le_power2[of "u t"]]
      by (simp add: power2_eq_square algebra_simps; linarith)
    have VV: "b * (v t)^2 - ?v * (c * (?u + ?v)) \<le> v t * dv t"
      using order_trans[OF abs_ge_minus_self errV]
      by (simp add: power2_eq_square algebra_simps; linarith)
    have bound: "c * (?u + ?v) * (?v + e^2 * ?u) \<le> b/2 * (v t)^2"
    proof -
      have "c * (?u + ?v) * (?v + e^2 * ?u) \<le> c * ((1 + 1/e) * ?v) * ((1+e) * ?v)"
      proof -
        have pos1: "0 \<le> c * (?u + ?v)" by (rule mult_nonneg_nonneg[OF less_imp_le[OF c]]) simp
        have pos2: "0 \<le> ?v + e^2 * ?u" by simp
        show ?thesis
          by (rule mult_mono'[OF mult_left_mono[OF uvsum less_imp_le[OF c]] evsum pos1 pos2])
      qed
      also have "\<dots> = (c * ?scale) * (?v)^2"
        by (simp only: mult_ac power2_eq_square)
      also have "\<dots> = b/2 * (v t)^2"
      proof -
        have cancel: "(b/2) / z * z = b/2" if "z \<noteq> 0" for z :: real
          by (rule nonzero_eq_divide_eq[OF that, THEN iffD1]) (rule refl)
        have c_eq: "c = (b/2)/?scale" unfolding c_def by (simp only: divide_divide_eq_left mult.commute)
        show ?thesis using cancel[OF less_imp_neq[OF sc, symmetric]] c_eq
          by (simp only: c_eq power2_abs)
      qed
      finally show ?thesis .
    qed
    have h: "b/2 * (v t)^2 \<le> v t * dv t - e^2 * (u t * du t)"
      using bound VV mult_left_mono[OF UU zero_le_power2[of e]] by (simp add: algebra_simps; linarith)
    have ve: "?v * (c * (?u + ?v)) \<le> c * (?u + ?v) * (?v + e^2 * ?u)"
    proof -
      have "?v \<le> ?v + e^2 * ?u" by simp
      from mult_left_mono[OF this, of "c * (?u + ?v)"] c show ?thesis by (simp add: mult.commute)
    qed
    have v2: "0 < (v t)^2" using vp by simp
    have pos: "0 < b/2 * (v t)^2" using v2 beta by simp
    from less_le_trans[OF pos h] have ww: "?W' t < 0" by simp
    have eq: "b * (v t)^2 = 2 * (b/2 * (v t)^2)" by (simp add: mult_ac)
    have calc: "0 < p" if "v \<le> q" "2 * q-v \<le> p" "0 < q" for p q v :: real
      using that by linarith
    have vv: "0 < v t * dv t" by (rule calc[OF order_trans[OF ve bound] VV[simplified eq] pos])
    show ?thesis using ww vv v2 by blast
  qed
  have "\<bar>v t\<bar> < e * \<bar>u t\<bar>" if t: "S \<le> t" for t
  proof (rule ccontr)
    assume "\<not> \<bar>v t\<bar> < e * \<bar>u t\<bar>"
    then have "(e * \<bar>u t\<bar>)^2 \<le> (v t)^2"
      using e by (simp add: abs_le_square_iff[symmetric] abs_mult)
    then have init: "?W t \<le> 0" by (simp add: power_mult_distrib)
    have keep: "?W T \<le> 0" if T: "t \<le> T" for T
    proof -
      let ?f = "\<lambda>j::unit. ?W"
      let ?g = "\<lambda>j::unit. ?W'"
      have fin: "finite ({()}::unit set)" and mem: "() \<in> {()}" by simp_all
      have d: "(?f j has_real_derivative ?g j u) (at u)"
        if "j \<in> {()}" "t \<le> u" "u \<le> T" for j u by (rule Wder)
      have start: "?f j t \<le> 0" if "j \<in> {()}" for j using init by simp
      have inward: "?g j u < 0"
        if "j \<in> {()}" "t \<le> u" "u < T" "?f j u = 0"
           "\<And>k. k \<in> {()} \<Longrightarrow> ?f k u \<le> 0" for j u
        using exterior[of u] t that by auto
      from Fence.barriers[OF fin d start inward mem T order_refl] show ?thesis by simp
    qed
    have v2: "0 < (v t)^2" using exterior[OF t init] by simp
    have step: "(v t)^2 \<le> (v T)^2" if T: "t \<le> T" for T
    proof (rule DERIV_nonneg_imp_nondecreasing[OF T])
      fix x assume x: "t \<le> x" "x \<le> T"
      have "S \<le> x" using t x by simp
      from exterior[OF this keep[OF x(1)]] Vder[of x]
      show "\<exists>D. ((\<lambda>t. (v t)^2) has_real_derivative D) (at x) \<and> 0 \<le> D"
        by (intro exI[of _ "2 * v x * dv x"]) (simp add: mult.assoc)
    qed
    have L: "((\<lambda>t. (v t)^2) \<longlongrightarrow> 0) at_top"
      using tendsto_power[OF limit, of 2] by simp
    have "(v t)^2 \<le> 0"
      by (rule tendsto_le[OF _ L tendsto_const])
         (simp, rule eventually_at_top_linorderI[of t], intro step)
    with v2 show False by simp
  qed
  then show ?thesis by (rule eventually_at_top_linorderI[of S])
qed

lemma derivative_remainder_along_path:
  fixes g D :: "real \<times> real \<Rightarrow> real \<times> real"
  assumes g0: "g 0 = 0" and dg: "(g has_derivative D) (at 0)"
    and lim: "(q \<longlongrightarrow> 0) at_top"
  assumes "0 < e"
  shows "eventually (\<lambda>t.
      \<bar>fst (g (q t) - D (q t))\<bar> \<le> e * (\<bar>fst (q t)\<bar> + \<bar>snd (q t)\<bar>) \<and>
      \<bar>snd (g (q t) - D (q t))\<bar> \<le> e * (\<bar>fst (q t)\<bar> + \<bar>snd (q t)\<bar>)) at_top"
proof -
  from dg have lin: "bounded_linear D" unfolding has_derivative_at by blast
  interpret Lin: bounded_linear D by (rule lin)
  have zero: "D 0 = 0" by (rule Lin.zero)
  from dg have "((\<lambda>z. norm (g z - D z) / norm z) \<midarrow>0\<rightarrow> 0)"
    unfolding has_derivative_at by (simp add: g0)
  from LIM_D[OF this assms(4)] obtain d where d: "0 < d"
    "\<And>z. z \<noteq> 0 \<Longrightarrow> norm z < d \<Longrightarrow> norm (norm (g z - D z) / norm z - 0) < e"
    by (auto simp: dist_norm)
  have close: "eventually (\<lambda>t. norm (q t) < d) at_top"
    using order_tendstoD(2)[OF tendsto_norm[OF lim], of d] d(1) by simp
  have rem_local: "norm (g z - D z) \<le> e * norm z" if "norm z < d" for z
  proof (cases "z=0")
    case True then show ?thesis by (simp add: g0 zero)
  next
    case False
    from d(2)[OF False that] False have "norm (g z - D z) < e * norm z"
      by (simp add: real_norm_def abs_divide pos_divide_less_eq)
    then show ?thesis by simp
  qed
  from close show ?thesis
  proof eventually_elim
    fix t assume "norm (q t) < d"
    then have rem: "norm (g (q t) - D (q t)) \<le> e * norm (q t)" by (rule rem_local)
    from norm_Pair_le[of "fst (q t)" "snd (q t)"] have
      "norm (q t) \<le> \<bar>fst (q t)\<bar> + \<bar>snd (q t)\<bar>" by (simp add: real_norm_def)
    from mult_left_mono[OF this less_imp_le[OF assms(4)]] rem
    have bound: "norm (g (q t)-D (q t)) \<le> e * (\<bar>fst (q t)\<bar> + \<bar>snd (q t)\<bar>)" by linarith
    let ?r = "g (q t) - D (q t)"
    have f: "norm (fst ?r) \<le> norm ?r" using norm_fst_le[of "fst ?r" "snd ?r"] by (simp only: prod.collapse)
    have g: "norm (snd ?r) \<le> norm ?r" using norm_snd_le[of "snd ?r" "fst ?r"] by (simp only: prod.collapse)
    show "\<bar>fst (g (q t) - D (q t))\<bar> \<le> e * (\<bar>fst (q t)\<bar> + \<bar>snd (q t)\<bar>) \<and>
          \<bar>snd (g (q t) - D (q t))\<bar> \<le> e * (\<bar>fst (q t)\<bar> + \<bar>snd (q t)\<bar>)"
      using order_trans[OF f bound] order_trans[OF g bound] by (simp add: real_norm_def)
  qed
qed

lemma slope_of_saddle_approach:
  fixes g :: "real \<times> real \<Rightarrow> real \<times> real" and x y :: "real \<Rightarrow> real"
  assumes m: "0 < m" and h: "0 < h" and det: "f * c < h^2" and e: "0 < e"
    and g0: "g 0 = 0"
    and D: "(g has_derivative (\<lambda>z. (m*(f * fst z+h * snd z), h * fst z+c * snd z))) (at 0)"
    and ode: "\<And>v. (x has_real_derivative -fst (g (x v,y v))) (at v)"
      "\<And>v. (y has_real_derivative -snd (g (x v,y v))) (at v)"
    and lim: "((\<lambda>t. (x t,y t)) \<longlongrightarrow> 0) at_top"
    and moving: "\<And>t. (x t,y t) \<noteq> 0"
  shows "eventually (\<lambda>t. \<bar>x t - saddle_slope f h c m * y t\<bar> < e * \<bar>y t\<bar>) at_top"
proof -
  define k where "k = saddle_slope f h c m"
  define j where "j = m/k"
  let ?l = "h * k+c"
  let ?n = "m * f-h * k"
  from saddle_slope_spec[OF m h det, folded k_def]
  have k: "0 < k" and root: "h * k^2+c * k = m*(f * k+h)" and l: "0 < ?l" and n: "?n < 0" by blast+
  have j: "0 < j" unfolding j_def by (rule divide_pos_pos[OF m k])
  have K: "0 < k+j" by (rule add_pos_pos[OF k j])
  have J: "j * k=m" unfolding j_def using k by simp
  have eq: "m * h = k*(?l-m * f)" using root by (simp add: power2_eq_square algebra_simps)
  have jh: "j * h = ?l-m * f"
  proof -
    have "k*(j * h) = m * h" using J by (simp add: mult_ac)
    with eq k show ?thesis by simp
  qed
  let ?P = "\<lambda>z::real\<times>real. (fst z+j * snd z, fst z-k * snd z)"
  let ?Q = "\<lambda>z::real\<times>real. ((k * fst z+j * snd z)/(k+j), (fst z-snd z)/(k+j))"
  let ?L = "\<lambda>z::real\<times>real. (m*(f * fst z+h * snd z),h * fst z+c * snd z)"
  let ?u = "\<lambda>t. x t+j * y t"
  let ?v = "\<lambda>t. x t-k * y t"
  let ?w = "\<lambda>t. (?u t,?v t)"
  let ?g = "\<lambda>z. - ?P (g (?Q z))"
  let ?M = "\<lambda>z::real\<times>real. (-?l * fst z,-?n * snd z)"
  have Kn: "k+j \<noteq> 0" using K by simp
  have QP: "?Q (?P z) = z" for z
  proof (cases z)
    case (Pair a b)
    have ea: "k*(a+j * b)+j*(a-k * b) = a*(k+j)" by (simp add: algebra_simps)
    have eb: "a+j * b-(a-k * b) = b*(k+j)" by (simp add: algebra_simps)
    show ?thesis unfolding Pair
      by (simp only: fst_conv snd_conv ea eb prod.inject nonzero_divide_eq_eq[OF Kn])
  qed
  have PQ: "?P (?Q z) = z" for z
  proof (cases z)
    case (Pair a b)
    have dist_div: "c*(a-b)/(k+j) = c*((a-b)/(k+j))" for c
      by (simp only: divide_inverse mult.assoc)
    have ea: "k * a+j * b+j*(a-b) = a*(k+j)" by (simp add: algebra_simps)
    have eb: "k * a+j * b-k*(a-b) = b*(k+j)" by (simp add: algebra_simps)
    show ?thesis unfolding Pair
      by (simp only: fst_conv snd_conv dist_div[symmetric] add_divide_distrib[symmetric]
          diff_divide_distrib[symmetric] ea eb prod.inject nonzero_divide_eq_eq[OF Kn])
  qed
  have first: "m*(f * x+h * y)+j*(h * x+c * y) = ?l*(x+j * y)" for x y
  proof -
    have fh: "m * f+j * h = ?l" using jh by simp
    have ch: "m * h+j * c = ?l * j" using J by (simp add: algebra_simps)
    have "m*(f * x+h * y)+j*(h * x+c * y) = (m * f+j * h)*x+(m * h+j * c)*y"
      by (simp add: algebra_simps)
    then show ?thesis by (simp only: fh ch distrib_left mult.assoc)
  qed
  have second: "m*(f * x+h * y)-k*(h * x+c * y) = ?n*(x-k * y)" for x y
  proof -
    have "m * h-k * c = -?n * k" using root by (simp add: power2_eq_square algebra_simps)
    moreover have "m*(f * x+h * y)-k*(h * x+c * y) = ?n * x+(m * h-k * c)*y"
      by (simp add: algebra_simps)
    ultimately show ?thesis by (simp only: distrib_left mult.assoc mult_minus_left diff_conv_add_uminus mult_minus_right)
  qed
  have conjugacy: "-?P (?L (?Q z)) = ?M z" for z
  proof -
    have a: "fst (?Q z) + j * snd (?Q z) = fst z" using arg_cong[OF PQ[of z], of fst] by (simp only: fst_conv)
    have b: "fst (?Q z) - k * snd (?Q z) = snd z" using arg_cong[OF PQ[of z], of snd] by (simp only: snd_conv)
    have "-?P (?L (?Q z)) =
      (-?l * (fst (?Q z)+j * snd (?Q z)), -?n * (fst (?Q z)-k * snd (?Q z)))"
      by (simp only: uminus_prod_def fst_conv snd_conv first second minus_mult_left)
    moreover have "(-?l * (fst (?Q z)+j * snd (?Q z)), -?n * (fst (?Q z)-k * snd (?Q z))) = ?M z"
      by (simp only: a b)
    ultimately show ?thesis by (rule trans)
  qed
  have dQ: "(?Q has_derivative ?Q) (at 0)"
    using Kn by (auto intro!: derivative_eq_intros)
  have dG: "(g has_derivative ?L) (at (?Q 0))" using D by (simp add: zero_prod_def)
  have dP: "((\<lambda>z. -?P z) has_derivative (\<lambda>z. -?P z)) (at (g (?Q 0)))"
    by (auto intro!: derivative_eq_intros)
  have dg: "(?g has_derivative ?M) (at 0)"
    using has_derivative_compose[OF has_derivative_compose[OF dQ dG] dP]
    by (simp only: comp_def conjugacy)
  have q0: "?Q 0 = 0" by (simp add: zero_prod_def)
  have gz: "?g 0 = 0" unfolding q0 g0 by (simp add: zero_prod_def uminus_prod_def)
  have wlim: "(?w \<longlongrightarrow> 0) at_top"
  proof -
    have x: "(x \<longlongrightarrow> 0) at_top" and y: "(y \<longlongrightarrow> 0) at_top"
      using tendsto_fst[OF lim] tendsto_snd[OF lim] by (simp_all add: zero_prod_def)
    have jy: "((\<lambda>t. j * y t) \<longlongrightarrow> 0) at_top"
      using tendsto_mult[OF tendsto_const[of j] y] by simp
    have ky: "((\<lambda>t. k * y t) \<longlongrightarrow> 0) at_top"
      using tendsto_mult[OF tendsto_const[of k] y] by simp
    show ?thesis using tendsto_Pair[OF tendsto_add[OF x jy] tendsto_diff[OF x ky]]
      by (simp add: zero_prod_def)
  qed
  have uv: "\<And>t. (?u has_real_derivative fst (?g (?w t))) (at t)"
    "\<And>t. (?v has_real_derivative snd (?g (?w t))) (at t)"
  proof -
    fix t
    have qt: "?Q (?w t) = (x t,y t)" using QP[of "(x t,y t)"] by (simp only: fst_conv snd_conv)
    show "(?u has_real_derivative fst (?g (?w t))) (at t)"
      using DERIV_add[OF ode(1)[of t] DERIV_cmult[OF ode(2)[of t], of j]] unfolding qt by (simp add: uminus_prod_def)
    show "(?v has_real_derivative snd (?g (?w t))) (at t)"
      using DERIV_diff[OF ode(1)[of t] DERIV_cmult[OF ode(2)[of t], of k]] unfolding qt by (simp add: uminus_prod_def)
  qed
  have nz: "?u t \<noteq> 0 \<or> ?v t \<noteq> 0" for t
    using QP[of "(x t,y t)"] moving[of t] by (auto simp: zero_prod_def)
  have vlim: "(?v \<longlongrightarrow> 0) at_top" using tendsto_snd[OF wlim] by simp
  have small: "eventually (\<lambda>t.
       \<bar>fst (?g (?w t)) + ?l * ?u t\<bar> \<le> r * (\<bar>?u t\<bar> + \<bar>?v t\<bar>) \<and>
       \<bar>snd (?g (?w t)) - (-?n) * ?v t\<bar> \<le> r * (\<bar>?u t\<bar> + \<bar>?v t\<bar>)) at_top"
    if "0 < r" for r
  proof -
    have first: "fst (?g (?w t) - ?M (?w t)) = fst (?g (?w t)) + ?l * ?u t" for t
      by (simp add: algebra_simps)
    have second: "snd (?g (?w t) - ?M (?w t)) = snd (?g (?w t)) - (-?n) * ?v t" for t
      by simp
    from derivative_remainder_along_path[OF gz dg wlim that]
    show ?thesis by (rule eventually_mono) (simp add: algebra_simps)
  qed
  define d where "d = min (1/2) (e/(2*(k+j)))"
  have d: "0 < d" unfolding d_def using e K by (simp add: zero_less_divide_iff)
  have half: "d \<le> 1/2" unfolding d_def by (rule min.cobounded1)
  have ed: "2 * d*(k+j) \<le> e"
  proof -
    have den: "0 < 2*(k+j)" using K by simp
    have "d \<le> e/(2*(k+j))" unfolding d_def by (rule min.cobounded2)
    then have "d * (2*(k+j)) \<le> e" using den by (simp only: pos_le_divide_eq)
    then show ?thesis by (simp add: mult_ac)
  qed
  have cone: "eventually (\<lambda>t. \<bar>?v t\<bar> < d * \<bar>?u t\<bar>) at_top"
    by (rule stable_cone_from_remainder[OF l _ d uv nz vlim small]) (use n in simp)
  from cone show ?thesis
  proof eventually_elim
    fix t assume v: "\<bar>?v t\<bar> < d * \<bar>?u t\<bar>"
    have "?u t = ?v t + (k+j)*y t" by (simp add: algebra_simps)
    from abs_triangle_ineq[of "?v t" "(k+j)*y t"] this K
    have U: "\<bar>?u t\<bar> \<le> \<bar>?v t\<bar> + (k+j)*\<bar>y t\<bar>" by (simp add: abs_mult)
    from mult_left_mono[OF U less_imp_le[OF d]] v
    have V: "\<bar>?v t\<bar> < d * (\<bar>?v t\<bar> + (k+j)*\<bar>y t\<bar>)" by linarith
    from mult_right_mono[OF half abs_ge_zero[of "?v t"]]
      mult_right_mono[OF ed abs_ge_zero[of "y t"]] V
    have "\<bar>?v t\<bar> < e * \<bar>y t\<bar>" by (simp add: algebra_simps; linarith)
    then show "\<bar>x t-saddle_slope f h c m * y t\<bar> < e*\<bar>y t\<bar>" unfolding k_def .
  qed
qed

definition flow_diagonal_a where "flow_diagonal_a P y = -2 * pev P y"

definition flow_coupling where
  "flow_coupling P Q x y = 2 * (pev (pder Q) y - x * pev (pder P) y)"

definition flow_diagonal_b where
  "flow_diagonal_b P Q x y = 2 * x * pev (pder (pder Q)) y - x^2 * pev (pder (pder P)) y"

context
  fixes P Q :: "real list"
begin

interpretation N: model P Q 0 .

lemma saddle_matrix_signs:
  assumes s: "e = 1 \<or> e = -1" and det: "N.hessian_det x y < 0"
  shows "(e * flow_diagonal_a P y) * (e * flow_diagonal_b P Q x y) < (e * flow_coupling P Q x y)^2"
proof -
  have h: "N.hessian_det x y = flow_diagonal_a P y * flow_diagonal_b P Q x y - (flow_coupling P Q x y)^2"
    unfolding N.hessian_det_def flow_diagonal_a_def flow_diagonal_b_def flow_coupling_def
    by (simp add: power2_eq_square algebra_simps)
  from s det show ?thesis unfolding h by (auto simp: power2_eq_square algebra_simps)
qed

lemma normalized_saddle_direction:
  fixes X Y :: "real \<Rightarrow> real"
  assumes m: "0 < m" and e: "e = 1 \<or> e = -1" and d: "0 < d"
    and stat: "N.gradient_flow_field (x,y) = 0"
    and det: "N.hessian_det x y < 0"
    and coupling: "0 < e * flow_coupling P Q x y"
    and ode: "\<And>t. (X has_real_derivative -(e * m) * N.Fa (X t) (Y t)) (at t)"
      "\<And>t. (Y has_real_derivative -e * N.Fb (X t) (Y t)) (at t)"
    and lim: "((\<lambda>t. (X t,Y t)) \<longlongrightarrow> (x,y)) at_top"
    and moving: "\<And>t. (X t,Y t) \<noteq> (x,y)"
  shows "eventually (\<lambda>t. \<bar>X t-x-saddle_slope (e * flow_diagonal_a P y)
    (e * flow_coupling P Q x y) (e * flow_diagonal_b P Q x y) m * (Y t-y)\<bar> < d * \<bar>Y t-y\<bar>) at_top"
proof -
  let ?f = "e * flow_diagonal_a P y"
  let ?h = "e * flow_coupling P Q x y"
  let ?c = "e * flow_diagonal_b P Q x y"
  let ?S = "\<lambda>q::real\<times>real. (x+fst q,y+snd q)"
  let ?M = "\<lambda>q::real\<times>real. (e * m * fst q,e * snd q)"
  let ?g = "\<lambda>q. ?M (N.gradient_flow_field (?S q))"
  have s0: "?S 0 = (x,y)" by (simp add: zero_prod_def)
  have g0: "?g 0 = 0" unfolding s0 stat by (simp add: zero_prod_def)
  have shift: "(?S has_derivative (\<lambda>q. q)) (at 0)"
    by (auto intro!: derivative_eq_intros)
  have j: "(N.gradient_flow_field has_derivative N.gradient_flow_derivative (x,y)) (at (?S 0))"
    using N.gradient_flow_has_derivative[of "(x,y)"] by simp
  have mul: "(?M has_derivative ?M) (at (N.gradient_flow_field (?S 0)))"
    by (auto intro!: derivative_eq_intros)
  have matrix: "?M (N.gradient_flow_derivative (x,y) q) =
      (m*(?f * fst q+?h * snd q),?h * fst q+?c * snd q)" for q
    unfolding N.gradient_flow_derivative_def flow_diagonal_a_def flow_coupling_def flow_diagonal_b_def
    by (simp add: algebra_simps)
  have deriv: "(?g has_derivative (\<lambda>q. (m*(?f * fst q+?h * snd q),?h * fst q+?c * snd q))) (at 0)"
    using has_derivative_compose[OF has_derivative_compose[OF shift j] mul]
    by (simp only: comp_def matrix)
  let ?X = "\<lambda>t. X t-x"
  let ?Y = "\<lambda>t. Y t-y"
  have xy: "((\<lambda>t. (?X t,?Y t)) \<longlongrightarrow> 0) at_top"
  proof -
    have X: "(X \<longlongrightarrow> x) at_top" and Y: "(Y \<longlongrightarrow> y) at_top"
      using tendsto_fst[OF lim] tendsto_snd[OF lim] by simp_all
    show ?thesis using tendsto_Pair[OF tendsto_diff[OF X tendsto_const[of x]]
       tendsto_diff[OF Y tendsto_const[of y]]] by (simp add: zero_prod_def)
  qed
  have dX: "(?X has_real_derivative -fst (?g (?X t,?Y t))) (at t)" for t
    using DERIV_diff[OF ode(1)[of t] DERIV_const[of x]] by (simp add: N.gradient_flow_field_def)
  have dY: "(?Y has_real_derivative -snd (?g (?X t,?Y t))) (at t)" for t
    using DERIV_diff[OF ode(2)[of t] DERIV_const[of y]] by (simp add: N.gradient_flow_field_def)
  have nz: "(?X t,?Y t) \<noteq> 0" for t using moving[of t] by (simp add: zero_prod_def)
  show ?thesis
    by (rule slope_of_saddle_approach[where g="?g", OF m coupling saddle_matrix_signs[OF e det] d g0 deriv dX dY xy nz])
qed

end

end
