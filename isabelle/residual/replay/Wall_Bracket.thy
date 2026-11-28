theory Wall_Bracket
  imports Spong_Uphill.Graph_Cell "HOL-Analysis.Elementary_Metric_Spaces"
begin

section \<open>Comparison of the two shooting graphs\<close>

lemma wall_first_contact:
  fixes w :: "real \<Rightarrow> real"
  assumes T: "0 < T"
    and cont: "\<And>t. t \<in> {0..T} \<Longrightarrow> isCont w t"
    and init: "w 0 = 0" "(w has_real_derivative d) (at 0)" "0 < d"
    and contact: "\<And>t. t \<in> {0<..T} \<Longrightarrow> w t = 0 \<Longrightarrow>
       \<exists>v>0. (w has_real_derivative v) (at t)"
  shows "0 < w T"
proof (rule ccontr)
  assume no: "\<not> 0 < w T"
  from DERIV_pos_inc_right[OF init(2,3)] obtain e where e: "0 < e"
    "\<forall>h>0. h < e \<longrightarrow> w 0 < w (0+h)" by blast
  let ?a = "min e T / 2"
  have a: "0 < ?a" "?a < T" "?a < e" using T e(1) by (auto simp: min_def)
  have pos: "0 < w ?a" using e(2) init(1) a by simp
  have ct: "\<And>t. ?a \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> isCont (\<lambda>x. -w x) t"
    using a cont by (auto intro: isCont_minus)
  have low: "-w ?a \<le> 0" using pos by simp
  have high: "0 \<le> -w T" using no by simp
  from first_hit[OF ct less_imp_le[OF a(2)] low high] obtain t where hit: "?a \<le> t" "t \<le> T" "w t = 0"
    "\<forall>x. ?a \<le> x \<and> x \<le> t \<longrightarrow> 0 \<le> w x"
    by force
  have strict: "?a < t" using hit(1,3) pos by (auto simp: le_less)
  from contact[OF _ hit(3)] hit(2) strict a(1) obtain v where
    v: "0 < v" "(w has_real_derivative v) (at t)" by auto
  from DERIV_pos_inc_left[OF v(2,1)] obtain g where g: "0 < g"
    "\<forall>h>0. h < g \<longrightarrow> w (t-h) < w t" by blast
  let ?h = "min g (t-?a) / 2"
  have h: "0 < ?h" "?h < g" "?a \<le> t-?h" "t-?h \<le> t"
  proof -
    have positive: "0 < min g (t-?a)" using strict g(1) by simp
    have left: "min g (t-?a) \<le> g" by simp
    have right: "min g (t-?a) \<le> t-?a" by simp
    have half: "?h < min g (t-?a)" using positive
      by (simp only: divide_less_eq zero_less_numeral if_True mult_2_right less_add_same_cancel1)
    show "0 < ?h" using positive by simp
    show "?h < g" by (rule less_le_trans[OF half left])
    from less_le_trans[OF half right] have "?h + ?a < t" by (simp only: less_diff_eq)
    then have "?a < t-?h" by (simp only: less_diff_eq add.commute)
    then show "?a \<le> t-?h" by (rule less_imp_le)
    show "t-?h \<le> t" using positive by simp
  qed
  have "w (t-?h) < w t" by (rule g(2)[rule_format, OF h(1,2)])
  then have "w (t-?h) < 0" unfolding hit(3) .
  moreover have "0 \<le> w (t-?h)" by (rule hit(4)[rule_format]) (rule conjI[OF h(3,4)])
  ultimately show False by linarith
qed

text \<open>
  The graph coordinates increase from each saddle to the common rung.
  Thus the unstable equation has a positive multiplier, and the target
  stable equation, traversed backwards in the spatial coordinate, has a
  negative multiplier. Comparison needs a strict sign only at a contact.
\<close>

lemma wall_shot_order:
  fixes f g :: "real \<Rightarrow> real"
  assumes T: "0 < T" and order: "m < n" "k < l"
    and base: "f 0 = g 0"
      "(f has_real_derivative k) (at 0)" "(g has_real_derivative l) (at 0)"
    and ode: "\<And>t. t \<in> {0<..T} \<Longrightarrow>
      (f has_real_derivative m * R t (f t)) (at t)"
      "\<And>t. t \<in> {0<..T} \<Longrightarrow>
      (g has_real_derivative n * R t (g t)) (at t)"
    and field: "\<And>t. t \<in> {0<..T} \<Longrightarrow> f t = g t \<Longrightarrow> 0 < R t (f t)"
  shows "f T < g T"
proof -
  let ?w = "\<lambda>t. g t - f t"
  have cont: "isCont ?w t" if t: "t \<in> {0..T}" for t
  proof (cases "t = 0")
    case True
    then show ?thesis using DERIV_diff[OF base(3,2), THEN DERIV_isCont] by simp
  next
    case False
    have "t \<in> {0<..T}" using False t by auto
    then show ?thesis using ode by (intro continuous_intros DERIV_isCont) blast+
  qed
  have start: "?w 0 = 0" "(?w has_real_derivative l-k) (at 0)" "0 < l-k"
    using base order by (auto intro: DERIV_diff)
  have contact: "\<exists>v>0. (?w has_real_derivative v) (at t)"
    if t: "t \<in> {0<..T}" "g t - f t = 0" for t
  proof -
    have eq: "f t = g t" using t(2) by simp
    have "0 < (n-m) * R t (f t)"
      using order field[OF t(1) eq] by simp
    moreover have "(?w has_real_derivative (n-m) * R t (f t)) (at t)"
      using DERIV_diff[OF ode(2)[OF t(1)] ode(1)[OF t(1)]] eq
      by (simp add: algebra_simps)
    ultimately show ?thesis by blast
  qed
  from wall_first_contact[OF T cont start contact] show ?thesis by simp
qed

lemma wall_positive_eigenslope_order:
  fixes a b c f m n k l :: real
  assumes a: "0 < a" and b: "0 < b" and mu: "0 < m" "m < n"
    and pos: "0 < k" "0 < l" "0 < f*k+b"
    and roots: "a*k^2+c*k = m*(f*k+b)" "a*l^2+c*l = n*(f*l+b)"
  shows "k < l"
proof -
  have eq: "a*l^2+(c-n*f)*l = n*b" using roots(2) by (simp add: algebra_simps)
  have neg: "a*k^2+(c-n*f)*k-n*b < 0"
  proof -
    have "0 < (n-m)*(f*k+b)" using mu pos by simp
    moreover have "a*k^2+(c-n*f)*k-n*b = -((n-m)*(f*k+b))"
      using roots(1) by (simp add: algebra_simps)
    ultimately show ?thesis by simp
  qed
  have fact: "l*(a*k^2+(c-n*f)*k-n*b) = (k-l)*(a*k*l+n*b)"
    using arg_cong[OF eq, of "\<lambda>x. k*x"]
    by (simp add: algebra_simps power2_eq_square)
  have "0 < a*k*l+n*b" using a b mu pos by (intro add_pos_pos mult_pos_pos) auto
  moreover have "(k-l)*(a*k*l+n*b) < 0" unfolding fact[symmetric]
    using pos(2) neg by (rule mult_pos_neg)
  ultimately show ?thesis by (simp add: mult_less_0_iff)
qed

definition wall_eigenslope_data where
  "wall_eigenslope_data I (k :: real \<Rightarrow> real) a b c f \<longleftrightarrow>
    0 < a \<and> 0 < b \<and>
    (\<forall>p\<in>I. 0 < k p \<and> 0 < f*k p+b \<and>
      a*(k p)^2+c*k p = p^2*(f*k p+b))"

lemma wall_eigenslope_mono:
  assumes data: "wall_eigenslope_data I k a b c f"
    and positive: "\<And>p. p \<in> I \<Longrightarrow> 0 < p"
  shows "strict_mono_on I k"
proof (rule strict_mono_onI)
  fix p q
  assume p: "p \<in> I" and q: "q \<in> I" and pq: "p < q"
  have squares: "p^2 < q^2"
    by (rule power_strict_mono[OF pq less_imp_le[OF positive[OF p]]]) simp
  have "0 < p^2" using positive[OF p] by simp
  with data p q squares show "k p < k q"
    unfolding wall_eigenslope_data_def by (metis wall_positive_eigenslope_order)
qed

section \<open>Endpoint replay and the unique zero\<close>

definition wall_endpoint_signs where
  "wall_endpoint_signs u0 s0 u1 s1 =
    (snd u0 < fst s0 \<and> snd s1 < fst u1)"

lemma wall_endpoint_signs_sound:
  fixes U0 S0 U1 S1 :: real
  assumes "wall_endpoint_signs u0 s0 u1 s1"
    "U0 \<in> {fst u0..snd u0}" "S0 \<in> {fst s0..snd s0}"
    "U1 \<in> {fst u1..snd u1}" "S1 \<in> {fst s1..snd s1}"
  shows "U0-S0 < 0" "0 < U1-S1"
proof -
  show "U0-S0 < 0" using assms(1-3)
    unfolding wall_endpoint_signs_def by (simp; linarith)
  show "0 < U1-S1" using assms(1,4,5)
    unfolding wall_endpoint_signs_def by (simp; linarith)
qed

theorem checked_wall_unique:
  fixes U S :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes interval: "l \<le> a" "a < b" "b \<le> r"
    and parameter: "0 < l"
    and signs: "wall_endpoint_signs u0 s0 u1 s1"
    and Tu: "0 < Tu" and Ts: "0 < Ts"
    and initial: "\<And>p. p \<in> {l..r} \<Longrightarrow>
      U p 0 = u" "\<And>p. p \<in> {l..r} \<Longrightarrow> S p 0 = s"
    and launchU: "\<And>p. p \<in> {l..r} \<Longrightarrow>
      (U p has_real_derivative ku p) (at 0)"
    and launchS: "\<And>p. p \<in> {l..r} \<Longrightarrow>
      (S p has_real_derivative -ks p) (at 0)"
    and slopeU: "wall_eigenslope_data {l..r} ku Au Bu Cu Fu"
    and slopeS: "wall_eigenslope_data {l..r} ks As Bs Cs Fs"
    and solveU: "\<And>p t. p \<in> {l..r} \<Longrightarrow> t \<in> {0<..Tu} \<Longrightarrow>
      (U p has_real_derivative p^2 * Pu t (U p t)) (at t)"
    and solveS: "\<And>p t. p \<in> {l..r} \<Longrightarrow> t \<in> {0<..Ts} \<Longrightarrow>
      (S p has_real_derivative -(p^2) * Ps t (S p t)) (at t)"
    and positiveU: "\<And>p t. p \<in> {l..r} \<Longrightarrow> t \<in> {0<..Tu} \<Longrightarrow>
      0 < Pu t (U p t)"
    and positiveS: "\<And>p t. p \<in> {l..r} \<Longrightarrow> t \<in> {0<..Ts} \<Longrightarrow>
      0 < Ps t (S p t)"
    and continuous: "continuous_on {a..b} (\<lambda>p. U p Tu - S p Ts)"
    and endpoints: "U a Tu \<in> {fst u0..snd u0}" "S a Ts \<in> {fst s0..snd s0}"
      "U b Tu \<in> {fst u1..snd u1}" "S b Ts \<in> {fst s1..snd s1}"
  shows "\<exists>p. a < p \<and> p < b \<and> U p Tu = S p Ts \<and>
    (\<forall>q\<in>{l..r}. U q Tu = S q Ts \<longrightarrow> q = p)"
proof -
  have positive: "0 < p" if "p \<in> {l..r}" for p using parameter that by auto
  have slopes: "strict_mono_on {l..r} ku" "strict_mono_on {l..r} ks"
    using wall_eigenslope_mono[OF slopeU positive] wall_eigenslope_mono[OF slopeS positive]
    by simp_all
  have monotone: "U p Tu - S p Ts < U q Tu - S q Ts"
    if p: "p \<in> {l..r}" and q: "q \<in> {l..r}" and pq: "p < q" for p q
  proof -
    have pos: "0 < p" using parameter p by auto
    have squares: "p^2 < q^2" by (rule power_strict_mono[OF pq less_imp_le[OF pos]]) simp
    have u: "ku p < ku q" and s: "ks p < ks q"
      using slopes p q pq by (auto simp: strict_mono_on_def)
    have iu: "U p 0 = U q 0" and i_s: "S q 0 = S p 0" using initial[OF p] initial[OF q] by simp_all
    have "U p Tu < U q Tu"
    proof (rule wall_shot_order[OF Tu squares u iu launchU[OF p] launchU[OF q]
          solveU[OF p] solveU[OF q]])
      fix t
      assume "t \<in> {0<..Tu}"
      then show "0 < Pu t (U p t)" by (rule positiveU[OF p])
    qed
    moreover have "S q Ts < S p Ts"
    proof -
      have parameter_order: "-(q^2) < -(p^2)" using squares by simp
      have slope_order: "-ks q < -ks p" using s by simp
      show ?thesis
      proof (rule wall_shot_order[OF Ts parameter_order slope_order i_s launchS[OF q]
              launchS[OF p] solveS[OF q] solveS[OF p]])
        fix t
        assume "t \<in> {0<..Ts}"
        then show "0 < Ps t (S q t)" by (rule positiveS[OF q])
      qed
    qed
    ultimately show ?thesis by linarith
  qed
  from wall_endpoint_signs_sound[OF signs endpoints] have signs':
    "U a Tu - S a Ts < 0" "0 < U b Tu - S b Ts" by simp_all
  have "\<exists>p. a \<le> p \<and> p \<le> b \<and> U p Tu - S p Ts = 0"
    by (rule IVT'[OF _ _ _ continuous]) (use signs' interval in auto)
  then obtain p where p: "a \<le> p" "p \<le> b" "U p Tu = S p Ts" by auto
  have inside: "a < p" "p < b" using p signs' by (auto simp: le_less)
  have pin: "p \<in> {l..r}" using p interval by simp
  have unique: "q = p" if q: "q \<in> {l..r}" "U q Tu = S q Ts" for q
  proof (rule linorder_cases[of q p])
    assume "q < p"
    from monotone[OF q(1) pin this] p(3) q(2) show ?thesis by simp
  next
    assume "q = p" then show ?thesis .
  next
    assume "p < q"
    from monotone[OF pin q(1) this] p(3) q(2) show ?thesis by simp
  qed
  show ?thesis using inside p(3) unique by blast
qed

text \<open>
  A bound from above on the state derivative suffices for parameter
  dependence. At a saddle the scalar graph equation can have a negative
  singular state derivative, so a two-sided Lipschitz bound would discard
  the useful contraction near the launch.
\<close>

lemma wall_squared_growth:
  fixes w d :: "real \<Rightarrow> real"
  assumes T: "0 < T" and k: "0 \<le> k"
    and cont: "continuous_on {0..T} w" and zero: "w 0 = 0"
    and deriv: "\<And>t. t \<in> {0<..<T} \<Longrightarrow>
      (w has_real_derivative d t) (at t)"
    and growth: "\<And>t. t \<in> {0<..<T} \<Longrightarrow>
      2 * w t * d t \<le> k * (w t)^2 + E^2"
  shows "\<bar>w T\<bar> \<le> sqrt (T * exp (k*T)) * \<bar>E\<bar>"
proof -
  let ?g = "\<lambda>t. exp (-k*t) * (w t)^2 - E^2*t"
  have c: "continuous_on {0..T} ?g" by (intro continuous_intros cont)
  have dg: "(?g has_real_derivative
      exp (-k*t) * (2 * w t * d t - k*(w t)^2) - E^2) (at t)"
    if "t \<in> {0<..<T}" for t
    by (auto intro!: derivative_eq_intros deriv[OF that] simp: algebra_simps power2_eq_square)
  have nonpos: "exp (-k*t) * (2 * w t * d t - k*(w t)^2) - E^2 \<le> 0"
    if "t \<in> {0<..<T}" for t
  proof -
    have "0 \<le> t" using that by simp
    then have ex: "exp (-k*t) \<le> 1" using k by simp
    have "exp (-k*t) * (2 * w t * d t - k*(w t)^2) \<le> exp (-k*t) * E^2"
      by (intro mult_left_mono) (use growth[OF that] in auto)
    also have "\<dots> \<le> E^2" using mult_right_mono[OF ex zero_le_power2, of E] by simp
    finally show ?thesis by simp
  qed
  have dif: "?g differentiable (at t)" if "0 < t" "t < T" for t
    using that dg unfolding real_differentiable_def atLeastLessThan_iff greaterThanLessThan_iff by blast
  from MVT[OF T c dif] obtain t v where
    t: "t \<in> {0<..<T}" and v: "(?g has_real_derivative v) (at t)"
    and diff: "?g T - ?g 0 = T*v" by auto
  have "v \<le> 0" using DERIV_unique[OF v dg[OF t]] nonpos[OF t] by simp
  then have "T*v \<le> 0" using T by (simp add: mult_le_0_iff)
  with diff zero have upper: "exp (-k*T) * (w T)^2 \<le> E^2*T" by simp
  have cancel: "exp (k*T) * exp (-k*T) = 1" by (simp flip: exp_add)
  have scaled: "exp (k*T) * (exp (-k*T) * (w T)^2) \<le> exp (k*T) * (E^2*T)"
    by (rule mult_left_mono[OF upper exp_ge_zero])
  have eq: "exp (k*T) * (exp (-k*T) * (w T)^2) = (w T)^2"
    unfolding mult.assoc[symmetric] cancel by simp
  have "(w T)^2 \<le> T * exp (k*T) * E^2" using scaled unfolding eq by (simp add: mult_ac)
  from real_sqrt_le_mono[OF this] show ?thesis by (simp add: real_sqrt_mult)
qed

lemma wall_shot_dependence:
  fixes X :: "real \<Rightarrow> real \<Rightarrow> real"
  fixes F :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
  assumes T: "0 < T" and K: "0 \<le> K" and M: "0 \<le> M"
    and cont: "\<And>p. p \<in> I \<Longrightarrow> continuous_on {0..T} (X p)"
    and base: "\<And>p. p \<in> I \<Longrightarrow> X p 0 = z"
    and ode: "\<And>p t. p \<in> I \<Longrightarrow> t \<in> {0<..<T} \<Longrightarrow>
      (X p has_real_derivative F p t (X p t)) (at t)"
    and state: "\<And>p q t. p \<in> I \<Longrightarrow> q \<in> I \<Longrightarrow> t \<in> {0<..<T} \<Longrightarrow>
      (X p t - X q t) * (F p t (X p t) - F p t (X q t)) \<le> K * (X p t - X q t)^2"
    and param: "\<And>p q t. p \<in> I \<Longrightarrow> q \<in> I \<Longrightarrow> t \<in> {0<..<T} \<Longrightarrow>
      \<bar>F p t (X q t) - F q t (X q t)\<bar> \<le> M * \<bar>m p - m q\<bar>"
    and p: "p \<in> I" and q: "q \<in> I"
  shows "dist (X p T) (X q T) \<le> (sqrt (T * exp ((2*K+1)*T)) * M) * dist (m p) (m q)"
proof -
  let ?w = "\<lambda>t. X p t - X q t"
  let ?D = "\<lambda>t. F p t (X p t) - F q t (X q t)"
  let ?E = "M * \<bar>m p - m q\<bar>"
  have cont': "continuous_on {0..T} ?w" by (intro continuous_intros cont p q)
  have D: "(?w has_real_derivative ?D t) (at t)" if "t \<in> {0<..<T}" for t
    by (rule DERIV_diff[OF ode[OF p that] ode[OF q that]])
  have bound: "2 * ?w t * ?D t \<le> (2*K+1) * (?w t)^2 + ?E^2"
    if t: "t \<in> {0<..<T}" for t
  proof -
    let ?V = "F p t (X q t) - F q t (X q t)"
    have state': "?w t * (F p t (X p t) - F p t (X q t)) \<le> K * (?w t)^2"
      by (rule state[OF p q t])
    have "?w t * ?V \<le> \<bar>?w t * ?V\<bar>" by simp
    also have "\<dots> \<le> \<bar>?w t\<bar> * ?E"
      unfolding abs_mult by (intro mult_left_mono param[OF p q t]) simp
    finally have product: "?w t * ?V \<le> \<bar>?w t\<bar> * ?E" .
    have "2 * \<bar>?w t\<bar> * ?E \<le> (?w t)^2 + ?E^2"
      using zero_le_power2[of "\<bar>?w t\<bar> - ?E"]
      by (simp only: power2_diff power2_abs; linarith)
    with product state' show ?thesis by (simp add: algebra_simps; linarith)
  qed
  have "0 \<le> 2*K+1" using K by simp
  from wall_squared_growth[OF T this cont' _ D bound] base[OF p] base[OF q] M
  show ?thesis by (simp add: dist_real_def abs_mult mult.assoc)
qed

lemma wall_shot_continuous:
  fixes X :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes T: "0 < T" and K: "0 \<le> K" and M: "0 \<le> M"
    and cont: "\<And>p. p \<in> I \<Longrightarrow> continuous_on {0..T} (X p)"
    and base: "\<And>p. p \<in> I \<Longrightarrow> X p 0 = z"
    and ode: "\<And>p t. p \<in> I \<Longrightarrow> t \<in> {0<..<T} \<Longrightarrow>
      (X p has_real_derivative F p t (X p t)) (at t)"
    and state: "\<And>p q t. p \<in> I \<Longrightarrow> q \<in> I \<Longrightarrow> t \<in> {0<..<T} \<Longrightarrow>
      (X p t - X q t) * (F p t (X p t) - F p t (X q t)) \<le> K * (X p t - X q t)^2"
    and param: "\<And>p q t. p \<in> I \<Longrightarrow> q \<in> I \<Longrightarrow> t \<in> {0<..<T} \<Longrightarrow>
      \<bar>F p t (X q t) - F q t (X q t)\<bar> \<le> M * \<bar>m p - m q\<bar>"
    and m: "continuous_on I m"
  shows "continuous_on I (\<lambda>p. X p T)"
proof (rule continuous_onI)
  fix p e :: real
  assume e: "0 < e" and p: "p \<in> I"
  let ?C = "sqrt (T * exp ((2*K+1)*T)) * M"
  have nonneg: "0 \<le> ?C" using T M by simp
  have "0 < e / (1 + ?C)" using e nonneg by simp
  from continuous_onE[OF m p this] obtain d where d: "0 < d" and
    near: "\<And>q. q \<in> I \<Longrightarrow> dist q p \<le> d \<Longrightarrow> dist (m q) (m p) < e / (1 + ?C)"
    by blast
  show "\<exists>d>0. \<forall>q\<in>I. dist q p < d \<longrightarrow> dist (X q T) (X p T) \<le> e"
  proof (intro exI[of _ d] conjI ballI impI d)
    fix q assume q: "q \<in> I" and qp: "dist q p < d"
    have "dist (X q T) (X p T) \<le> ?C * dist (m q) (m p)"
      by (rule wall_shot_dependence[where F=F and m=m, OF T K M cont base ode state param q p])
    also have "\<dots> \<le> (1 + ?C) * dist (m q) (m p)"
      by (intro mult_right_mono) simp_all
    also have "\<dots> \<le> e"
      using near[OF q less_imp_le[OF qp]] nonneg by (simp add: less_divide_eq mult.commute)
    finally show "dist (X q T) (X p T) \<le> e" .
  qed
qed


lemma wall_state_secant:
  fixes f :: "real \<Rightarrow> real"
  assumes bound: "\<And>v. v \<in> {min x y..max x y} \<Longrightarrow>
    \<exists>D. (f has_real_derivative D) (at v) \<and> D \<le> K"
  shows "(x-y) * (f x-f y) \<le> K * (x-y)^2"
proof (cases "x = y")
  case True
  then show ?thesis by simp
next
  case False
  let ?l = "min x y"
  let ?r = "max x y"
  have lt: "?l < ?r" using False by auto
  have c: "continuous_on {?l..?r} f"
    by (rule continuous_at_imp_continuous_on) (use bound DERIV_isCont in blast)
  have d: "f differentiable (at v)" if "?l < v" "v < ?r" for v
    unfolding real_differentiable_def using bound[of v] that by auto
  from MVT[OF lt c d] obtain v D where v: "?l < v" "v < ?r"
    and der: "(f has_real_derivative D) (at v)" and eq: "f ?r-f ?l = (?r-?l)*D" by blast
  have "D \<le> K" using v bound[of v] DERIV_unique[OF der] by auto
  then have "(x-y)^2 * D \<le> (x-y)^2 * K" by (rule mult_left_mono[OF _ zero_le_power2])
  moreover have "(x-y) * (f x-f y) = (x-y)^2 * D"
  proof -
    have "f x-f y = (x-y)*D"
    proof (cases "x < y")
      case True
      have "f y-f x = (y-x)*D" using eq True by (simp add: min_def max_def)
      then show ?thesis by (simp add: algebra_simps; linarith)
    next
      case False
      have "y \<le> x" using False by simp
      with eq show ?thesis by simp
    qed
    then show ?thesis by (simp add: power2_eq_square mult.assoc)
  qed
  ultimately show ?thesis by (simp add: mult.commute)
qed

definition wall_shot_bounds where
  "wall_shot_bounds I T m R X K M \<longleftrightarrow>
    0 \<le> K \<and> 0 \<le> M \<and>
    (\<forall>p\<in>I. \<forall>q\<in>I. \<forall>t\<in>{0<..<T}.
       \<bar>R t (X q t)\<bar> \<le> M \<and>
       (\<forall>v\<in>{min (X p t) (X q t)..max (X p t) (X q t)}.
          \<exists>D. ((\<lambda>x. m p * R t x) has_real_derivative D) (at v) \<and> D \<le> K))"

lemma wall_rheostat_shot_continuous:
  fixes X :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes T: "0 < T"
    and base: "\<And>p. p \<in> I \<Longrightarrow> X p 0 = z"
    and launch: "\<And>p. p \<in> I \<Longrightarrow> (X p has_real_derivative k p) (at 0)"
    and ode: "\<And>p t. p \<in> I \<Longrightarrow> t \<in> {0<..T} \<Longrightarrow>
      (X p has_real_derivative (s*p^2) * R t (X p t)) (at t)"
    and bounds: "wall_shot_bounds I T (\<lambda>p. s*p^2) R X K M"
  shows "continuous_on I (\<lambda>p. X p T)"
proof -
  let ?m = "\<lambda>p. s*p^2"
  let ?F = "\<lambda>p t x. ?m p * R t x"
  from bounds have K: "0 \<le> K" and M: "0 \<le> M" unfolding wall_shot_bounds_def by blast+
  have cm: "continuous_on I ?m" by (intro continuous_intros)
  have c: "continuous_on {0..T} (X p)" if p: "p \<in> I" for p
  proof (rule continuous_at_imp_continuous_on, intro ballI)
    fix t assume t: "t \<in> {0..T}"
    show "isCont (X p) t"
    proof (cases "t = 0")
      case True
      then show ?thesis using DERIV_isCont[OF launch[OF p]] by simp
    next
      case False
      have tt: "t \<in> {0<..T}" using False t by (simp add: le_less)
      show ?thesis by (rule DERIV_isCont[OF ode[OF p tt]])
    qed
  qed
  have ode': "(X p has_real_derivative ?F p t (X p t)) (at t)"
    if p: "p \<in> I" and t: "t \<in> {0<..<T}" for p t
    by (rule ode[OF p]) (use t in auto)
  have state: "(X p t-X q t) * (?F p t (X p t)-?F p t (X q t)) \<le> K*(X p t-X q t)^2"
    if "p \<in> I" "q \<in> I" "t \<in> {0<..<T}" for p q t
    by (rule wall_state_secant) (use bounds that in \<open>auto simp: wall_shot_bounds_def\<close>)
  have param: "\<bar>?F p t (X q t)-?F q t (X q t)\<bar> \<le> M * \<bar>?m p-?m q\<bar>"
    if "p \<in> I" "q \<in> I" "t \<in> {0<..<T}" for p q t
  proof -
    have "\<bar>R t (X q t)\<bar> \<le> M"
      using bounds that unfolding wall_shot_bounds_def by blast
    then have "\<bar>?m p-?m q\<bar> * \<bar>R t (X q t)\<bar> \<le> M * \<bar>?m p-?m q\<bar>"
      using mult_left_mono[OF _ abs_ge_zero, of "\<bar>R t (X q t)\<bar>" M "?m p-?m q"]
      by (simp only: mult.commute)
    moreover have "?F p t (X q t)-?F q t (X q t) = (?m p-?m q) * R t (X q t)"
      by (rule left_diff_distrib[symmetric])
    ultimately show ?thesis by (simp only: abs_mult)
  qed
  from wall_shot_continuous[where F="?F" and m="?m", OF T K M c base ode' state param cm]
  show ?thesis .
qed

theorem checked_wall_unique_from_shot_bounds:
  fixes U S :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes interval: "l \<le> a" "a < b" "b \<le> r"
    and parameter: "0 < l"
    and signs: "wall_endpoint_signs u0 s0 u1 s1"
    and Tu: "0 < Tu" and Ts: "0 < Ts"
    and initial: "\<And>p. p \<in> {l..r} \<Longrightarrow>
      U p 0 = u" "\<And>p. p \<in> {l..r} \<Longrightarrow> S p 0 = s"
    and launchU: "\<And>p. p \<in> {l..r} \<Longrightarrow>
      (U p has_real_derivative ku p) (at 0)"
    and launchS: "\<And>p. p \<in> {l..r} \<Longrightarrow>
      (S p has_real_derivative -ks p) (at 0)"
    and slopeU: "wall_eigenslope_data {l..r} ku Au Bu Cu Fu"
    and slopeS: "wall_eigenslope_data {l..r} ks As Bs Cs Fs"
    and solveU: "\<And>p t. p \<in> {l..r} \<Longrightarrow> t \<in> {0<..Tu} \<Longrightarrow>
      (U p has_real_derivative p^2 * Pu t (U p t)) (at t)"
    and solveS: "\<And>p t. p \<in> {l..r} \<Longrightarrow> t \<in> {0<..Ts} \<Longrightarrow>
      (S p has_real_derivative -(p^2) * Ps t (S p t)) (at t)"
    and positiveU: "\<And>p t. p \<in> {l..r} \<Longrightarrow> t \<in> {0<..Tu} \<Longrightarrow>
      0 < Pu t (U p t)"
    and positiveS: "\<And>p t. p \<in> {l..r} \<Longrightarrow> t \<in> {0<..Ts} \<Longrightarrow>
      0 < Ps t (S p t)"
    and boundsU: "wall_shot_bounds {l..r} Tu (\<lambda>p. p^2) Pu U Ku Mu"
    and boundsS: "wall_shot_bounds {l..r} Ts (\<lambda>p. -(p^2)) Ps S Ks Ms"
    and endpoints: "U a Tu \<in> {fst u0..snd u0}" "S a Ts \<in> {fst s0..snd s0}"
      "U b Tu \<in> {fst u1..snd u1}" "S b Ts \<in> {fst s1..snd s1}"
  shows "\<exists>p. a < p \<and> p < b \<and> U p Tu = S p Ts \<and>
    (\<forall>q\<in>{l..r}. U q Tu = S q Ts \<longrightarrow> q = p)"
proof -
  have in_bracket: "{a..b} \<subseteq> {l..r}" using interval by auto
  have U: "continuous_on {l..r} (\<lambda>p. U p Tu)"
    by (rule wall_rheostat_shot_continuous[where s=1, OF Tu initial(1) launchU])
       (use solveU boundsU in auto)
  have S: "continuous_on {l..r} (\<lambda>p. S p Ts)"
    by (rule wall_rheostat_shot_continuous[where s="-1" and k="\<lambda>p. -ks p", OF Ts initial(2) launchS])
       (use solveS boundsS in auto)
  have continuous: "continuous_on {a..b} (\<lambda>p. U p Tu - S p Ts)"
    by (intro continuous_intros continuous_on_subset[OF U in_bracket]
                              continuous_on_subset[OF S in_bracket])
  show ?thesis
    by (rule checked_wall_unique[OF interval parameter signs Tu Ts initial launchU launchS
          slopeU slopeS solveU solveS positiveU positiveS continuous endpoints])
qed

end
