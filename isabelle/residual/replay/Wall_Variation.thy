theory Wall_Variation
  imports Wall_Bracket
begin

section \<open>Variation from a singular starting point\<close>

lemma wall_variation_error:
  fixes w a e :: "real \<Rightarrow> real"
  assumes dt: "d < T" and H: "0 \<le> H" and E: "0 \<le> E"
    and c: "continuous_on {d..T} w"
    and ode: "\<And>t. t \<in> {d<..<T} \<Longrightarrow>
      (w has_real_derivative a t * w t + e t) (at t)"
    and bounds: "\<And>t. t \<in> {d<..<T} \<Longrightarrow> a t \<le> H"
      "\<And>t. t \<in> {d<..<T} \<Longrightarrow> \<bar>e t\<bar> \<le> E"
  shows "(w T)^2 \<le> exp ((2*H+1)*(T-d)) * ((w d)^2 + E^2 * (T-d))"
proof -
  let ?k = "2*H+1"
  let ?g = "\<lambda>t. exp (-?k*(t-d)) * (w t)^2 - E^2*(t-d)"
  have c': "continuous_on {d..T} ?g" by (intro continuous_intros c)
  have g: "(?g has_real_derivative
      exp (-?k*(t-d)) * (2 * w t * (a t*w t+e t) - ?k*(w t)^2) - E^2) (at t)"
    if "t \<in> {d<..<T}" for t
    by (auto intro!: derivative_eq_intros ode[OF that] simp: algebra_simps power2_eq_square)
  have nonpos: "exp (-?k*(t-d)) * (2 * w t * (a t*w t+e t) - ?k*(w t)^2) - E^2 \<le> 0"
    if t: "t \<in> {d<..<T}" for t
  proof -
    have w2: "a t * (w t)^2 \<le> H * (w t)^2"
      by (rule mult_right_mono[OF bounds(1)[OF t] zero_le_power2])
    have "w t * e t \<le> \<bar>w t * e t\<bar>" by simp
    also have "\<dots> \<le> \<bar>w t\<bar> * E"
      unfolding abs_mult by (intro mult_left_mono bounds(2)[OF t] abs_ge_zero)
    finally have a: "w t * e t \<le> \<bar>w t\<bar> * E" .
    have "2 * \<bar>w t\<bar> * E \<le> (w t)^2 + E^2"
      using zero_le_power2[of "\<bar>w t\<bar>-E"] by (simp only: power2_diff power2_abs; linarith)
    with w2 a have b: "2 * w t * (a t*w t+e t) - ?k*(w t)^2 \<le> E^2"
      by (simp add: algebra_simps power2_eq_square; linarith)
    have neg: "-?k \<le> 0" using H by simp
    have td: "0 \<le> t-d" using t by simp
    have exp_bound: "exp (-?k*(t-d)) \<le> 1"
      using mult_nonpos_nonneg[OF neg td] by simp
    have "exp (-?k*(t-d)) * (2 * w t * (a t*w t+e t) - ?k*(w t)^2) \<le> exp (-?k*(t-d)) * E^2"
      by (rule mult_left_mono[OF b]) simp
    also have "\<dots> \<le> 1 * E^2" by (rule mult_right_mono[OF exp_bound zero_le_power2])
    finally show ?thesis by simp
  qed
  have "?g T \<le> ?g d"
  proof (rule DERIV_nonpos_imp_decreasing_open[OF less_imp_le[OF dt]])
    fix t assume "d < t" "t < T"
    then have "t \<in> {d<..<T}" by simp
    from g[OF this] nonpos[OF this]
    show "\<exists>v. (?g has_real_derivative v) (at t) \<and> v \<le> 0" by blast
  qed (rule c')
  then have w: "exp (-?k*(T-d)) * (w T)^2 \<le> (w d)^2 + E^2*(T-d)" by simp
  have cancel: "exp z * exp (-z) = 1" for z :: real by (simp flip: exp_add)
  have prod: "exp (?k*(T-d)) * exp (-?k*(T-d)) = 1"
    using cancel[of "?k*(T-d)"] by (simp only: minus_mult_left)
  from mult_left_mono[OF w exp_ge_zero, of "?k*(T-d)"] show ?thesis
    by (simp only: mult.assoc[symmetric] prod mult_1_left)
qed

lemma wall_variation_converges:
  fixes V :: "'p \<Rightarrow> real \<Rightarrow> real" and F :: "'p filter" and a B :: "real \<Rightarrow> real"
  assumes T: "0 < T" and H: "0 \<le> H" and F: "F \<noteq> principal {}"
    and cont: "eventually (\<lambda>p. continuous_on {0..T} (V p)) F"
    and start: "\<And>eps. 0 < eps \<Longrightarrow> \<exists>d\<in>{0<..<T}. eventually (\<lambda>p. \<bar>V p d\<bar> \<le> eps) F"
    and lin: "\<And>d eps. d \<in> {0<..<T} \<Longrightarrow> 0 < eps \<Longrightarrow>
      eventually (\<lambda>p. \<forall>t\<in>{d<..<T}.
        \<exists>e. \<bar>e\<bar> \<le> eps \<and> (V p has_real_derivative a t * V p t + B t + e) (at t)) F"
    and bound: "\<And>t. t \<in> {0<..<T} \<Longrightarrow> a t \<le> H"
  shows "\<exists>D. ((\<lambda>p. V p T) \<longlongrightarrow> D) F"
proof -
  let ?k = "2*H+1"
  let ?S = "exp (?k*T) * (1+T)"
  let ?f = "\<lambda>p. V p T"
  have S: "0 < ?S" using T by simp
  have cauchy: "cauchy_filter (filtermap ?f F)"
    unfolding cauchy_filter_metric_filtermap
  proof (intro allI impI)
    fix eps :: real assume eps: "0 < eps"
    let ?eta = "eps / (4 * sqrt ?S)"
    have eta: "0 < ?eta" using eps S by simp
    from start[OF eta] obtain d where d: "d \<in> {0<..<T}" and
      ini: "eventually (\<lambda>p. \<bar>V p d\<bar> \<le> ?eta) F" by blast
    let ?P = "\<lambda>p. continuous_on {0..T} (V p) \<and> \<bar>V p d\<bar> \<le> ?eta \<and>
      (\<forall>t\<in>{d<..<T}. \<exists>e. \<bar>e\<bar> \<le> ?eta \<and>
        (V p has_real_derivative a t * V p t + B t + e) (at t))"
    have ev: "eventually ?P F"
      by (intro eventually_conj cont ini lin[OF d eta])
    have close: "dist (?f p) (?f q) < eps" if p: "?P p" and q: "?P q" for p q
    proof -
      let ?w = "\<lambda>t. V p t - V q t"
      from p q have "\<bar>?w d\<bar> \<le> 2 * ?eta"
        using abs_triangle_ineq4[of "V p d" "V q d"] by linarith
      then have init: "(?w d)^2 \<le> (2 * ?eta)^2"
        using power_mono[of "\<bar>?w d\<bar>" "2*?eta" 2] by simp
      have cp: "continuous_on {d..T} (V p)" and cq: "continuous_on {d..T} (V q)"
        using p q d by (auto intro: continuous_on_subset)
      have cw: "continuous_on {d..T} ?w" by (intro continuous_intros cp cq)
      have eq: "\<exists>e. \<bar>e\<bar> \<le> 2*?eta \<and>
        (?w has_real_derivative a t * ?w t + e) (at t)" if t: "t \<in> {d<..<T}" for t
      proof -
        from p q t obtain ep eq where e: "\<bar>ep\<bar> \<le> ?eta" "\<bar>eq\<bar> \<le> ?eta"
          "(V p has_real_derivative a t * V p t + B t + ep) (at t)"
          "(V q has_real_derivative a t * V q t + B t + eq) (at t)" by blast
        have "\<bar>ep-eq\<bar> \<le> 2*?eta" using e abs_triangle_ineq4[of ep eq] by linarith
        moreover have "(?w has_real_derivative a t * ?w t + (ep-eq)) (at t)"
          using DERIV_diff[OF e(3,4)] by (simp add: algebra_simps)
        ultimately show ?thesis by blast
      qed
      define e where "e t = (SOME e. \<bar>e\<bar> \<le> 2*?eta \<and>
        (?w has_real_derivative a t * ?w t + e) (at t))" for t
      have ee: "\<bar>e t\<bar> \<le> 2*?eta" "(?w has_real_derivative a t * ?w t + e t) (at t)"
        if "t \<in> {d<..<T}" for t using someI_ex[OF eq[OF that]] unfolding e_def by blast+
      have diff: "0 < T-d" "0 < d" using d by simp_all
      have k: "0 \<le> ?k" using H by simp
      have ab: "a t \<le> H" if "t \<in> {d<..<T}" for t
        by (rule bound) (use d that in auto)
      have "(?w T)^2 \<le> exp (?k*(T-d)) * ((?w d)^2 + (2*?eta)^2*(T-d))"
        by (rule wall_variation_error[OF _ H _ cw ee(2) ab ee(1)]) (use d eta in auto)
      also have "\<dots> \<le> exp (?k*T) * ((2*?eta)^2 + (2*?eta)^2*T)"
      proof (rule mult_mono)
        show "exp (?k*(T-d)) \<le> exp (?k*T)" using diff k by (simp add: mult_left_mono)
        have "(2*?eta)^2*(T-d) \<le> (2*?eta)^2*T" using diff by (intro mult_left_mono) auto
        from add_mono[OF init this] show "(?w d)^2 + (2*?eta)^2*(T-d) \<le> (2*?eta)^2 + (2*?eta)^2*T" .
        show "0 \<le> exp (?k*T)" by simp
        show "0 \<le> (?w d)^2 + (2*?eta)^2*(T-d)"
          using diff by (intro add_nonneg_nonneg mult_nonneg_nonneg) auto
      qed
      also have "\<dots> = ?S * (2*?eta)^2"
        by (simp only: distrib_right distrib_left mult_ac)
      also have "\<dots> = eps^2/4"
      proof -
        have scale: "2*?eta = eps/(2*sqrt ?S)"
          using S by (simp add: field_simps)
        have two: "(2::real)^2 = 4" by simp
        have square: "(2*?eta)^2 = eps^2/(4*?S)"
          by (simp only: scale power_divide power_mult_distrib two
                real_sqrt_pow2[OF less_imp_le[OF S]])
        from S show ?thesis unfolding square by (simp add: field_simps)
      qed
      finally have estimate: "(?w T)^2 \<le> eps^2/4" .
      have pos2: "0 < eps^2" using eps by simp
      from estimate pos2 have "(?w T)^2 < eps^2" by linarith
      then have "\<bar>?w T\<bar>^2 < eps^2" by simp
      from power_less_imp_less_base[OF this less_imp_le[OF eps]] show ?thesis by (simp add: dist_real_def)
    qed
    show "\<exists>P. eventually P F \<and> (\<forall>p q. P p \<and> P q \<longrightarrow> dist (?f p) (?f q) < eps)"
      using ev close by blast
  qed
  have nb: "filtermap ?f F \<noteq> bot_class.bot" using F by (simp add: filtermap_bot_iff)
  from cauchy_filter_complete_converges[OF cauchy complete_UNIV _ nb] show ?thesis
    unfolding filterlim_def by simp
qed

section \<open>Uniform linearization away from the saddle\<close>

lemma wall_uniform_near_graph:
  fixes X :: "real \<Rightarrow> real" and f :: "real \<times> real \<Rightarrow> real"
  assumes X: "continuous_on {d..T} X"
    and graph: "(\<lambda>t. (t,X t)) ` {d..T} \<subseteq> U"
    and U: "open U" and f: "continuous_on U f" and eps: "0 < eps"
  obtains r where "0 < r"
    "\<And>t u. t \<in> {d..T} \<Longrightarrow> \<bar>u-X t\<bar> < r \<Longrightarrow>
      (t,u) \<in> U \<and> \<bar>f (t,u) - f (t,X t)\<bar> < eps"
proof -
  let ?G = "(\<lambda>t. (t,X t)) ` {d..T}"
  have cg: "compact ?G" by (rule compact_continuous_image) (intro continuous_intros X compact_Icc)+
  have closed: "closed (-U)" by (rule closed_Compl[OF U])
  have disjoint: "?G \<inter> -U = {}" using graph by auto
  from separate_compact_closed[OF cg closed disjoint] obtain rho where rho: "0 < rho"
    and sep: "\<And>z w. z \<in> ?G \<Longrightarrow> w \<notin> U \<Longrightarrow> rho \<le> dist z w" by auto
  let ?P = "{d..T} \<times> {-rho/2..rho/2}"
  let ?e = "\<lambda>z. (fst z,X (fst z)+snd z)"
  let ?K = "?e ` ?P"
  have on: "continuous_on ?P (\<lambda>z. X (fst z))"
    by (rule continuous_on_compose2[OF X]) (auto intro!: continuous_intros)
  have compact: "compact ?K" by (intro compact_continuous_image continuous_intros compact_Times compact_Icc on)
  have dist: "dist (t,u) (t,v) = \<bar>u-v\<bar>" for t u v :: real
    by (simp add: dist_prod_def dist_real_def)
  have K: "(t,u) \<in> ?K" if t: "t \<in> {d..T}" and u: "\<bar>u-X t\<bar> \<le> rho/2" for t u
  proof -
    have lo: "-(rho/2) \<le> u-X t" and hi: "u-X t \<le> rho/2"
      using abs_le_iff[THEN iffD1, OF u] by linarith+
    have uv: "u-X t \<in> {-rho/2..rho/2}" unfolding atLeastAtMost_iff
      using lo hi by (intro conjI; linarith)
    from imageI[OF SigmaI[OF t uv], where f="?e"] show ?thesis by simp
  qed
  have KU: "?K \<subseteq> U"
  proof
    fix z assume "z \<in> ?K"
    then obtain t h where z: "z = (t,X t+h)" "t \<in> {d..T}" "\<bar>h\<bar> \<le> rho/2"
      by (auto simp: abs_le_iff)
    have g: "(t,X t) \<in> ?G" using z(2) by blast
    show "z \<in> U"
    proof (rule ccontr)
      assume "z \<notin> U"
      from sep[OF g this] z(1) have "rho \<le> \<bar>h\<bar>" by (simp add: dist)
      with z(3) rho show False by linarith
    qed
  qed
  from uniformly_continuous_onE[OF compact_uniformly_continuous[OF continuous_on_subset[OF f KU] compact] eps]
  obtain r where r: "0 < r" and near: "\<And>z w. z \<in> ?K \<Longrightarrow> w \<in> ?K \<Longrightarrow>
     dist w z < r \<Longrightarrow> dist (f w) (f z) < eps" by blast
  have good: "(t,u) \<in> U \<and> \<bar>f (t,u) - f (t,X t)\<bar> < eps"
    if t: "t \<in> {d..T}" and u: "\<bar>u-X t\<bar> < min r (rho/2)" for t u
  proof -
    have xu: "(t,X t) \<in> ?K" using rho by (intro K[OF t]) simp
    have uu: "(t,u) \<in> ?K" using u by (intro K[OF t]) auto
    from near[OF xu uu] KU uu u show ?thesis by (auto simp: dist dist_real_def)
  qed
  from r rho have "0 < min r (rho/2)" by simp
  from that[OF this good] show thesis .
qed

lemma wall_local_secant:
  fixes R D :: "real \<Rightarrow> real"
  assumes r: "0 < r" and u: "\<bar>u-x\<bar> < r"
    and der: "\<And>v. \<bar>v-x\<bar> < r \<Longrightarrow> (R has_real_derivative D v) (at v)"
  obtains v where "\<bar>v-x\<bar> < r" "R u - R x = D v * (u-x)"
proof (cases "u = x")
  case True
  then show thesis by (intro that[of x]) (use r in auto)
next
  case False
  let ?I = "{min u x..max u x}"
  have near: "\<bar>v-x\<bar> < r" if v: "v \<in> ?I" for v
  proof -
    from v have lo: "min u x \<le> v" and hi: "v \<le> max u x" by simp_all
    have ux: "u-x < r" "-(u-x) < r" using abs_less_iff[THEN iffD1, OF u] by blast+
    show ?thesis
    proof (cases "u \<le> x")
      case True
      with lo hi have "u \<le> v" "v \<le> x" by simp_all
      with ux r show ?thesis unfolding abs_less_iff by (intro conjI; linarith)
    next
      case False
      with lo hi have "x \<le> v" "v \<le> u" by simp_all
      with ux r show ?thesis unfolding abs_less_iff by (intro conjI; linarith)
    qed
  qed
  have c: "continuous_on ?I R"
    by (rule continuous_at_imp_continuous_on) (auto intro: DERIV_isCont der near)
  have dd: "R differentiable (at v)" if "min u x < v" "v < max u x" for v
  proof -
    have "v \<in> ?I" using that by auto
    from der[OF near[OF this]] show ?thesis unfolding real_differentiable_def by (intro exI[of _ "D v"])
  qed
  have lt: "min u x < max u x" using False by simp
  from MVT[OF lt c dd] obtain E v where v: "min u x < v" "v < max u x"
    "(R has_real_derivative E) (at v)" "R (max u x)-R (min u x) = (max u x-min u x)*E"
    by blast
  have iv: "v \<in> ?I" using v by auto
  have "E = D v" by (rule DERIV_unique[OF v(3) der[OF near[OF iv]]])
  with v(4) have eq: "R (max u x)-R (min u x) = (max u x-min u x)*D v" by simp
  have "R u - R x = D v * (u-x)"
  proof (cases "u \<le> x")
    case True
    from eq[unfolded min.absorb1[OF True] max.absorb2[OF True]]
    show ?thesis by (simp add: algebra_simps; linarith)
  next
    case False
    then have xu: "x \<le> u" by simp
    from eq[unfolded min.absorb2[OF xu] max.absorb1[OF xu]]
    show ?thesis by (simp only: mult.commute)
  qed
  from that[OF near[OF iv] this] show thesis .
qed

lemma wall_parameter_near:
  fixes p l r d :: real
  assumes "l < p" "p < r" "0 < d"
  shows "eventually (\<lambda>q. q \<in> {l..r} \<and> q \<noteq> p \<and> \<bar>q-p\<bar> < d) (at p)"
  unfolding eventually_at
  by (intro exI[of _ "min d (min (p-l) (r-p))"]) (use assms in \<open>auto simp: dist_real_def abs_less_iff\<close>)

lemma wall_variation_linearized:
  fixes X :: "real \<Rightarrow> real \<Rightarrow> real"
    and R D :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes p: "0 < l" "l < p" "p < r" and T: "0 < T" and C: "0 \<le> C" and M: "0 \<le> M"
    and cont: "continuous_on {0..T} (X p)"
    and ode: "\<And>q t. q \<in> {l..r} \<Longrightarrow> t \<in> {0<..<T} \<Longrightarrow>
      (X q has_real_derivative q^2 * R t (X q t)) (at t)"
    and bound: "\<And>q t. q \<in> {l..r} \<Longrightarrow> q \<noteq> p \<Longrightarrow> t \<in> {0<..T} \<Longrightarrow>
      \<bar>(X q t-X p t)/(q-p)\<bar> \<le> C * sqrt t"
    and R: "\<And>t. t \<in> {0<..T} \<Longrightarrow> \<bar>R t (X p t)\<bar> \<le> M"
    and U: "open U" and graph: "\<And>t. t \<in> {0<..T} \<Longrightarrow> (t,X p t) \<in> U"
    and smooth: "continuous_on U (case_prod R)" "continuous_on U (case_prod D)"
      "\<And>t v. (t,v) \<in> U \<Longrightarrow> (R t has_real_derivative D t v) (at v)"
  fixes d eps :: real
  assumes d: "d \<in> {0<..<T}" and eps: "0 < eps"
  defines "V \<equiv> \<lambda>q t. (X q t-X p t)/(q-p)"
  shows "eventually (\<lambda>q. \<forall>t\<in>{d<..<T}. \<exists>e. \<bar>e\<bar> \<le> eps \<and>
    (V q has_real_derivative (p^2*D t (X p t)) * V q t + 2*p*R t (X p t) + e) (at t)) (at p)"
proof -
  let ?I = "{l..r}"
  let ?C = "C * sqrt T"
  let ?B = "p^2*?C + 2*r + M"
  let ?eta = "eps/(1+?B)"
  have B: "0 \<le> ?B" using p C M T by (intro add_nonneg_nonneg mult_nonneg_nonneg) auto
  then have eta: "0 < ?eta" using eps by simp
  have cx: "continuous_on {d..T} (X p)"
    by (rule continuous_on_subset[OF cont]) (use d in auto)
  have gr: "(\<lambda>t. (t, X p t)) ` {d..T} \<subseteq> U"
    using d by (auto intro!: graph)
  obtain rhoR where rhoR: "0 < rhoR" and nearR:
    "\<And>t v. t \<in> {d..T} \<Longrightarrow> \<bar>v-X p t\<bar> < rhoR \<Longrightarrow>
      (t,v) \<in> U \<and> \<bar>R t v - R t (X p t)\<bar> < ?eta"
    by (rule wall_uniform_near_graph[OF cx gr U smooth(1) eta]) auto
  obtain rhoD where rhoD: "0 < rhoD" and nearD:
    "\<And>t v. t \<in> {d..T} \<Longrightarrow> \<bar>v-X p t\<bar> < rhoD \<Longrightarrow>
      (t,v) \<in> U \<and> \<bar>D t v - D t (X p t)\<bar> < ?eta"
    by (rule wall_uniform_near_graph[OF cx gr U smooth(2) eta]) auto
  let ?rho = "min rhoR rhoD"
  let ?delta = "min ?eta (?rho/(1+?C))"
  have C': "0 \<le> ?C" using C T by (simp add: mult_nonneg_nonneg)
  have delta: "0 < ?delta" using eta rhoR rhoD C' by simp
  have P: "p \<in> ?I" using p by auto
  show ?thesis using wall_parameter_near[OF p(2,3) delta]
  proof (rule eventually_mono, intro ballI)
    fix q t
    assume q: "q \<in> ?I \<and> q \<noteq> p \<and> \<bar>q-p\<bar> < ?delta"
      and t: "t \<in> {d<..<T}"
    have qI: "q \<in> ?I" and qp: "q \<noteq> p" using q by auto
    have t': "t \<in> {0<..T}" "t \<in> {0<..<T}" "t \<in> {d..T}" using t d by auto
    have posqp: "0 \<le> q+p" and sumqp: "q+p \<le> 2*r" using p q by auto
    have b: "\<bar>V q t\<bar> \<le> ?C" unfolding V_def
      by (rule order_trans[OF bound[OF qI qp t'(1)]]) (use C t in \<open>auto intro!: mult_left_mono\<close>)
    have neq: "q-p \<noteq> 0" using qp by simp
    have shift: "X q t-X p t = V q t*(q-p)" unfolding V_def using neq by simp
    have "\<bar>X q t-X p t\<bar> \<le> ?C * \<bar>q-p\<bar>"
      unfolding shift abs_mult by (rule mult_right_mono[OF b abs_ge_zero])
    also have "\<dots> \<le> (1+?C) * \<bar>q-p\<bar>"
      by (rule mult_right_mono) simp_all
    also have "\<dots> < ?rho" using q C'
      by (auto simp: less_divide_eq mult.commute)
    finally have xnear: "\<bar>X q t-X p t\<bar> < ?rho" .
    have deriv: "(R t has_real_derivative D t v) (at v)" if "\<bar>v-X p t\<bar> < rhoD" for v
      by (rule smooth(3)) (use nearD[OF t'(3) that] in blast)
    obtain v where v: "\<bar>v-X p t\<bar> < rhoD"
      "R t (X q t)-R t (X p t) = D t v * (X q t-X p t)"
      by (rule wall_local_secant[OF rhoD _ deriv]) (use xnear in auto)
    have dclose: "\<bar>D t v-D t (X p t)\<bar> \<le> ?eta" using nearD[OF t'(3) v(1)] by simp
    have rclose: "\<bar>R t (X q t)-R t (X p t)\<bar> \<le> ?eta"
      using nearR[OF t'(3), of "X q t"] xnear by simp
    let ?a = "p^2*(D t v - D t (X p t))* V q t"
    let ?b = "(q+p)*(R t (X q t) - R t (X p t))"
    let ?c = "(q-p)*R t (X p t)"
    let ?e = "?a+?b+?c"
    have a: "\<bar>?a\<bar> \<le> (p^2*?C)*?eta"
    proof -
      have p2: "0 \<le> p^2" by simp
      have "\<bar>?a\<bar> = p^2 * (\<bar>D t v-D t (X p t)\<bar> * \<bar>V q t\<bar>)" by (simp add: abs_mult mult.assoc)
      also have "\<dots> \<le> p^2 * (?eta*?C)"
        by (rule mult_left_mono[OF mult_mono[OF dclose b less_imp_le[OF eta] abs_ge_zero] p2])
      finally show ?thesis by (simp only: mult_ac)
    qed
    have rr: "0 \<le> 2*r" using p by linarith
    have b': "\<bar>?b\<bar> \<le> (2*r)*?eta"
      using mult_mono[OF sumqp rclose rr abs_ge_zero] posqp
      by (simp add: abs_mult)
    have qpeta: "\<bar>q-p\<bar> \<le> ?eta" using q by auto
    have c': "\<bar>?c\<bar> \<le> M*?eta" unfolding abs_mult
      using mult_mono[OF qpeta R[OF t'(1)] less_imp_le[OF eta] abs_ge_zero]
      by (simp add: mult.commute)
    have "\<bar>?e\<bar> \<le> \<bar>?a+?b\<bar> + \<bar>?c\<bar>" by (rule abs_triangle_ineq)
    also have "\<dots> \<le> \<bar>?a\<bar> + \<bar>?b\<bar> + \<bar>?c\<bar>"
      by (rule add_right_mono[OF abs_triangle_ineq])
    also have "\<dots> \<le> ?B*?eta"
      using add_mono[OF add_mono[OF a b'] c'] by (simp only: distrib_right)
    also have "\<dots> \<le> eps" using B eps by (simp add: divide_le_eq mult.commute; linarith)
    finally have e: "\<bar>?e\<bar> \<le> eps" .
    have d0: "(V q has_real_derivative (q^2*R t (X q t) - p^2*R t (X p t))/(q-p)) (at t)"
      unfolding V_def divide_inverse by (rule DERIV_cmult_right[OF DERIV_diff[OF ode[OF qI t'(2)] ode[OF P t'(2)]]])
    have eq: "(q^2*R t (X q t) - p^2*R t (X p t))/(q-p) =
        (p^2*D t (X p t)) * V q t + 2*p*R t (X p t) + ?e"
    proof (subst nonzero_divide_eq_eq[OF neq])
      have diff: "q^2*R t (X q t) - p^2*R t (X p t) =
        (q^2-p^2)*R t (X q t) + p^2*(R t (X q t)-R t (X p t))" by (simp add: algebra_simps)
      have "q^2*R t (X q t) - p^2*R t (X p t) =
        (q^2-p^2)*R t (X q t) + p^2*(D t v * (V q t*(q-p)))"
        by (subst diff, subst v(2), subst shift) (rule refl)
      also have "\<dots> =
        ((p^2*D t (X p t)) * V q t + 2*p*R t (X p t) + ?e) * (q-p)"
        by (simp add: algebra_simps power2_eq_square)
      finally show "q^2*R t (X q t) - p^2*R t (X p t) =
        ((p^2*D t (X p t)) * V q t + 2*p*R t (X p t) + ?e) * (q-p)" .
    qed
    from d0[unfolded eq] e show "\<exists>e. \<bar>e\<bar> \<le> eps \<and>
       (V q has_real_derivative (p^2*D t (X p t)) * V q t + 2*p*R t (X p t) + e) (at t)"
      by (intro exI[of _ "?e"]) simp
  qed
qed

lemma wall_variation_positive:
  fixes V :: "'p \<Rightarrow> real \<Rightarrow> real" and F :: "'p filter" and a B :: "real \<Rightarrow> real"
  assumes d: "d < T" and F: "F \<noteq> principal {}"
    and coeff: "continuous_on {d..T} a" "continuous_on {d..T} B"
    and force: "\<And>t. t \<in> {d..T} \<Longrightarrow> 0 < B t"
    and cont: "eventually (\<lambda>p. continuous_on {d..T} (V p)) F"
    and pos: "eventually (\<lambda>p. \<forall>t\<in>{d..T}. 0 \<le> V p t) F"
    and lin: "\<And>eps. 0 < eps \<Longrightarrow>
      eventually (\<lambda>p. \<forall>t\<in>{d<..<T}.
        \<exists>e. \<bar>e\<bar> \<le> eps \<and> (V p has_real_derivative a t * V p t + B t + e) (at t)) F"
    and limit: "((\<lambda>p. V p T) \<longlongrightarrow> D) F"
  shows "0 < D"
proof -
  have ne: "{d..T} \<noteq> {}" using d by simp
  from continuous_attains_inf[OF compact_Icc ne coeff(1)] obtain u where
    amin: "\<And>t. t \<in> {d..T} \<Longrightarrow> a u \<le> a t" by blast
  from continuous_attains_inf[OF compact_Icc ne coeff(2)] obtain v where
    v: "v \<in> {d..T}" and bmin: "\<And>t. t \<in> {d..T} \<Longrightarrow> B v \<le> B t" by blast
  let ?c = "B v/2"
  let ?J = "max 0 (-a u)"
  have c: "0 < ?c" using force[OF v] by simp
  have J: "0 \<le> ?J" by simp
  let ?b = "exp (-?J*(T-d)) * (?c * (T-d))"
  have b: "0 < ?b" using c d by simp
  have ev: "eventually (\<lambda>p. ?b \<le> V p T) F"
    using eventually_conj[OF cont eventually_conj[OF pos lin[OF c]]]
  proof (rule eventually_mono)
    fix p assume h: "continuous_on {d..T} (V p) \<and> (\<forall>t\<in>{d..T}. 0 \<le> V p t) \<and>
      (\<forall>t\<in>{d<..<T}. \<exists>e. \<bar>e\<bar> \<le> ?c \<and>
         (V p has_real_derivative a t * V p t + B t + e) (at t))"
    let ?f = "\<lambda>t. exp (?J*(t-d)) * V p t - ?c*(t-d)"
    have cf: "continuous_on {d..T} ?f" by (intro continuous_intros) (use h in blast)
    have "?f d \<le> ?f T"
    proof (rule DERIV_nonneg_imp_increasing_open[OF less_imp_le[OF d] _ cf])
      fix t assume t: "d < t" "t < T"
      have "t \<in> {d<..<T}" using t by simp
      with h obtain e where e: "\<bar>e\<bar> \<le> ?c"
        "(V p has_real_derivative a t * V p t + B t + e) (at t)" by blast
      have t': "t \<in> {d..T}" using t by auto
      have ap: "0 \<le> ?J+a t" using amin[OF t'] by (simp add: max_def)
      have vp: "0 \<le> V p t" using h t' by blast
      have ec: "?c \<le> (?J+a t)*V p t + B t + e"
        using bmin[OF t'] e(1) mult_nonneg_nonneg[OF ap vp] by (simp only: abs_le_iff; linarith)
      have "1 \<le> exp (?J*(t-d))" using J t by (simp add: mult_nonneg_nonneg)
      from mult_mono[OF this ec exp_ge_zero less_imp_le[OF c], simplified] have
        "0 \<le> exp (?J*(t-d))*((?J+a t)*V p t + B t + e) - ?c" by simp
      moreover have "(?f has_real_derivative
        exp (?J*(t-d))*((?J+a t)*V p t + B t + e) - ?c) (at t)"
        by (auto intro!: derivative_eq_intros e(2) simp: algebra_simps)
      ultimately show "\<exists>v. (?f has_real_derivative v) (at t) \<and> 0 \<le> v" by blast
    qed
    moreover have "0 \<le> V p d" using h d by auto
    ultimately have "?c*(T-d) \<le> exp (?J*(T-d))*V p T" by simp
    from mult_left_mono[OF this exp_ge_zero, of "-?J*(T-d)"] show "?b \<le> V p T"
      by (simp add: mult.assoc[symmetric] flip: exp_add)
  qed
  have "?b \<le> D"
    using tendsto_lowerbound[OF limit ev] F by simp
  with b show ?thesis by linarith
qed

theorem wall_parameter_derivative:
  fixes X :: "real \<Rightarrow> real \<Rightarrow> real"
    and R D :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes lp: "0 < l" "l < p" "p < r" and T: "0 < T" and H: "0 \<le> H" and M: "0 \<le> M"
    and sign: "s = 1 \<or> s = -1"
    and cont: "\<And>q. q \<in> {l..r} \<Longrightarrow> continuous_on {0..T} (X q)"
    and init: "\<And>q. q \<in> {l..r} \<Longrightarrow> X q 0 = x"
    and ode: "\<And>q t. q \<in> {l..r} \<Longrightarrow> t \<in> {0<..<T} \<Longrightarrow>
      (X q has_real_derivative q^2 * R t (X q t)) (at t)"
    and state: "\<And>q v t. q \<in> {l..r} \<Longrightarrow> v \<in> {l..r} \<Longrightarrow> t \<in> {0<..<T} \<Longrightarrow>
      (X q t-X v t)*(q^2*R t (X q t)-q^2*R t (X v t)) \<le> H*(X q t-X v t)^2"
    and ratio: "\<And>q t. q \<in> {l..r} \<Longrightarrow> t \<in> {0<..T} \<Longrightarrow>
      \<bar>R t (X q t)\<bar> \<le> M"
    and U: "open U" and graph: "\<And>t. t \<in> {0<..T} \<Longrightarrow> (t,X p t) \<in> U"
    and smooth: "continuous_on U (case_prod R)" "continuous_on U (case_prod D)"
      "\<And>t v. (t,v) \<in> U \<Longrightarrow> (R t has_real_derivative D t v) (at v)"
    and coeff: "\<And>t. t \<in> {0<..<T} \<Longrightarrow> p^2*D t (X p t) \<le> H"
    and force: "\<And>t. t \<in> {0<..T} \<Longrightarrow> 0 < s*R t (X p t)"
    and order: "\<And>q t. q \<in> {l..r} \<Longrightarrow> p < q \<Longrightarrow> t \<in> {0<..T} \<Longrightarrow>
      s*X p t \<le> s*X q t"
  shows "\<exists>v>0. ((\<lambda>q. s*X q T) has_real_derivative v) (at p)"
proof -
  let ?I = "{l..r}"
  let ?k = "2*H+1"
  let ?C = "sqrt (exp (?k*T)) * M * (2*r)"
  let ?F = "\<lambda>q t u. q^2*R t u"
  let ?V = "\<lambda>q t. (X q t-X p t)/(q-p)"
  let ?W = "\<lambda>q t. s * ?V q t"
  let ?a = "\<lambda>t. p^2*D t (X p t)"
  let ?b = "\<lambda>t. 2*p*R t (X p t)"
  have pI: "p \<in> ?I" using lp by auto
  have p: "0 < p" using lp by linarith
  have k: "0 \<le> ?k" using H by simp
  have r: "0 < r" using lp by linarith
  have C: "0 \<le> ?C" using M r by (intro mult_nonneg_nonneg) auto
  have abs_s: "\<bar>s\<bar> = 1" using sign by auto
  have param: "\<bar>?F q t (X v t) - ?F v t (X v t)\<bar> \<le> M * \<bar>q^2-v^2\<bar>"
    if "q \<in> ?I" "v \<in> ?I" "t \<in> {0<..<T}" for q v t
  proof -
    have t: "t \<in> {0<..T}" using that by auto
    show ?thesis unfolding left_diff_distrib[symmetric] abs_mult
      using mult_left_mono[OF ratio[OF that(2) t] abs_ge_zero, of "q^2-v^2"] by (simp add: mult.commute)
  qed
  have bound: "\<bar>?V q t\<bar> \<le> ?C * sqrt t"
    if q: "q \<in> ?I" and qp: "q \<noteq> p" and t: "t \<in> {0<..T}" for q t
  proof -
    have tpos: "0 < t" using t by simp
    have ct: "continuous_on {0..t} (X v)" if "v \<in> ?I" for v
      by (rule continuous_on_subset[OF cont[OF that]]) (use t in auto)
    have odet: "(X q has_real_derivative ?F q u (X q u)) (at u)"
      if "q \<in> ?I" "u \<in> {0<..<t}" for q u
      by (rule ode[OF that(1)]) (use t that in auto)
    have st: "(X q u-X v u)*(?F q u (X q u)-?F q u (X v u)) \<le> H*(X q u-X v u)^2"
      if "q \<in> ?I" "v \<in> ?I" "u \<in> {0<..<t}" for q v u
      by (rule state[OF that(1,2)]) (use t that in auto)
    have pt: "\<bar>?F q u (X v u) - ?F v u (X v u)\<bar> \<le> M * \<bar>q^2-v^2\<bar>"
      if "q \<in> ?I" "v \<in> ?I" "u \<in> {0<..<t}" for q v u
      by (rule param[OF that(1,2)]) (use t that in auto)
    note dep = wall_shot_dependence[where F="?F" and m="\<lambda>q. q^2", OF tpos H M ct init odet st pt q pI]
    have ep: "exp (?k*t) \<le> exp (?k*T)" using t k by (simp add: mult_left_mono)
    have qp': "0 < q+p" "q+p \<le> 2*r" using lp q by auto
    have scale: "sqrt (t * exp (?k*t))*M*(q+p) \<le> ?C * sqrt t"
    proof -
      have "sqrt (exp (?k*t)) * (q+p) \<le> sqrt (exp (?k*T)) * (2*r)"
        by (rule mult_mono[OF real_sqrt_le_mono[OF ep] qp'(2) _ less_imp_le[OF qp'(1)]]) simp
      from mult_left_mono[OF this, of "sqrt t*M"] T M t show ?thesis
        by (simp add: real_sqrt_mult mult_ac mult_nonneg_nonneg)
    qed
    have id: "q^2-p^2 = (q-p)*(q+p)" by (simp add: power2_eq_square algebra_simps)
    have nei: "0 < \<bar>q-p\<bar>" using qp by simp
    from divide_right_mono[OF dep[unfolded dist_real_def id abs_mult] less_imp_le[OF nei]]
    have "\<bar>?V q t\<bar> \<le> sqrt (t*exp (?k*t))*M*(q+p)"
      using qp qp'(1) by (simp add: abs_divide mult_ac)
    from order_trans[OF this scale] show ?thesis .
  qed
  have wcont: "continuous_on {0..T} (?W q)" if "q \<in> ?I" "q \<noteq> p" for q
    by (intro continuous_intros cont[OF that(1)] cont[OF pI]) (use that in simp)
  have evc: "eventually (\<lambda>q. continuous_on {0..T} (?W q)) (at p)"
    using wall_parameter_near[OF lp(2,3) zero_less_one] by (rule eventually_mono) (use wcont in auto)
  have ini: "\<exists>d\<in>{0<..<T}. eventually (\<lambda>q. \<bar>?W q d\<bar> \<le> eps) (at p)"
    if eps: "0 < eps" for eps
  proof -
    have lim0: "((\<lambda>d. d::real) \<longlongrightarrow> 0) (nhds 0)" by (rule filterlim_ident)
    have lim: "((\<lambda>d. ?C*sqrt d) \<longlongrightarrow> 0) (nhds 0)"
      using tendsto_mult[OF tendsto_const[of ?C] tendsto_real_sqrt[OF lim0]] by simp
    from order_tendstoD(2)[OF lim eps] obtain delta where delta: "0 < delta"
      and small: "\<And>d. dist d 0 < delta \<Longrightarrow> ?C*sqrt d < eps"
      unfolding eventually_nhds_metric by blast
    let ?d = "min T delta / 2"
    have d: "?d \<in> {0<..<T}" "dist ?d 0 < delta" using T delta by (auto simp: dist_real_def min_def)
    have ev: "eventually (\<lambda>q. \<bar>?W q ?d\<bar> \<le> eps) (at p)"
      using wall_parameter_near[OF lp(2,3) zero_less_one]
    proof (rule eventually_mono)
      fix q assume q: "q \<in> ?I \<and> q \<noteq> p \<and> \<bar>q-p\<bar> < 1"
      from q have qI: "q \<in> ?I" "q \<noteq> p" by blast+
      have "\<bar>?V q ?d\<bar> \<le> ?C*sqrt ?d"
        by (rule bound[OF qI]) (use d in auto)
      with small[OF d(2)] abs_s show "\<bar>?W q ?d\<bar> \<le> eps" by (simp add: abs_mult)
    qed
    with d show ?thesis by blast
  qed
  have linear: "eventually (\<lambda>q. \<forall>t\<in>{d<..<T}. \<exists>e. \<bar>e\<bar> \<le> eps \<and>
      (?W q has_real_derivative ?a t * ?W q t + s*?b t + e) (at t)) (at p)"
    if "d \<in> {0<..<T}" "0 < eps" for d eps
  proof -
    have raw: "eventually (\<lambda>q. \<forall>t\<in>{d<..<T}. \<exists>e. \<bar>e\<bar> \<le> eps \<and>
        (?V q has_real_derivative ?a t * ?V q t + ?b t + e) (at t)) (at p)"
      by (rule wall_variation_linearized[where X=X and R=R and D=D and U=U and p=p and l=l and r=r and C="?C"
            and M=M and T=T, OF lp T C M cont[OF pI] ode bound ratio[OF pI] U graph smooth that])
    from raw show ?thesis
    proof (rule eventually_mono, intro ballI)
      fix q t
      assume v: "\<forall>t\<in>{d<..<T}. \<exists>e. \<bar>e\<bar> \<le> eps \<and>
        (?V q has_real_derivative ?a t * ?V q t + ?b t + e) (at t)" and t: "t \<in> {d<..<T}"
      from v t obtain e where e: "\<bar>e\<bar> \<le> eps"
        "(?V q has_real_derivative ?a t * ?V q t + ?b t + e) (at t)" by blast
      from DERIV_cmult[OF e(2), of s] have "(?W q has_real_derivative ?a t * ?W q t + s*?b t + s*e) (at t)"
        by (simp add: algebra_simps)
      with e(1) abs_s show "\<exists>e. \<bar>e\<bar> \<le> eps \<and>
        (?W q has_real_derivative ?a t * ?W q t + s*?b t + e) (at t)"
        by (intro exI[of _ "s*e"]) (simp add: abs_mult)
    qed
  qed
  have nontriv: "at p \<noteq> principal {}" by (simp add: at_neq_bot)
  from wall_variation_converges[OF T H nontriv evc ini linear coeff] obtain v where
    lim: "((\<lambda>q. ?W q T) \<longlongrightarrow> v) (at p)" by blast
  let ?d = "T/2"
  have d: "?d \<in> {0<..<T}" "?d < T" using T by simp_all
  have mono: "at_right p \<le> at p" by (rule at_le) simp_all
  have lower: "eventually (\<lambda>q. \<forall>t\<in>{?d..T}. 0 \<le> ?W q t) (at_right p)"
    using eventually_at_right_real[OF lp(3)]
  proof (rule eventually_mono, intro ballI)
    fix q t assume q: "q \<in> {p<..<r}" and t: "t \<in> {?d..T}"
    have qI: "q \<in> ?I" and qp: "p < q" using lp q by auto
    have t': "t \<in> {0<..T}" using T t by auto
    have "0 \<le> s * (X q t-X p t)" using order[OF qI qp t'] by (simp add: right_diff_distrib)
    from divide_nonneg_nonneg[OF this, of "q-p"] qp
    show "0 \<le> ?W q t" by simp
  qed
  have ct: "continuous_on {?d..T} (X p)"
    by (rule continuous_on_subset[OF cont[OF pI]]) (use T in auto)
  have G: "(\<lambda>t. (t,X p t)) ` {?d..T} \<subseteq> U" using T by (auto intro!: graph)
  have cg: "continuous_on {?d..T} (\<lambda>t. (t,X p t))" by (intro continuous_intros ct)
  have cd: "continuous_on {?d..T} (\<lambda>t. D t (X p t))"
    using continuous_on_compose2[OF smooth(2) cg G] by simp
  have cr: "continuous_on {?d..T} (\<lambda>t. R t (X p t))"
    using continuous_on_compose2[OF smooth(1) cg G] by simp
  have ca: "continuous_on {?d..T} ?a" by (intro continuous_intros cd)
  have cb: "continuous_on {?d..T} (\<lambda>t. s*?b t)" by (intro continuous_intros cr)
  have bp: "0 < s*?b t" if "t \<in> {?d..T}" for t
  proof -
    have "t \<in> {0<..T}" using T that by auto
    from force[OF this] p show ?thesis by (simp add: mult_ac)
  qed
  have c': "eventually (\<lambda>q. continuous_on {?d..T} (?W q)) (at_right p)"
    using filter_leD[OF mono evc]
  proof (rule eventually_mono)
    fix q assume "continuous_on {0..T} (?W q)"
    then show "continuous_on {?d..T} (?W q)"
      by (rule continuous_on_subset) (use T in auto)
  qed
  have lin': "eventually (\<lambda>q. \<forall>t\<in>{?d<..<T}. \<exists>e. \<bar>e\<bar> \<le> eps \<and>
      (?W q has_real_derivative ?a t * ?W q t + s*?b t + e) (at t)) (at_right p)"
    if "0 < eps" for eps by (rule filter_leD[OF mono linear[OF d(1) that]])
  have ntr: "at_right p \<noteq> principal {}" using trivial_limit_at_right_real[of p] by simp
  have vp: "0 < v"
    by (rule wall_variation_positive[OF d(2) ntr ca cb bp c' lower lin' tendsto_mono[OF mono lim]])
  have lim': "((\<lambda>q. (s*X q T-s*X p T)/(q-p)) \<longlongrightarrow> v) (at p)"
    using lim by (simp add: right_diff_distrib[symmetric] mult_ac)
  from lim' vp show ?thesis unfolding has_field_derivative_iff by blast
qed

end
