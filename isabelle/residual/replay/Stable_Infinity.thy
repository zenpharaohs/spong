theory Stable_Infinity
  imports Spong_Residual_Replay.Residual_Connection
    "HOL-Computational_Algebra.Polynomial"
begin

section \<open>Limits in a fixed-\<open>x\<close> ascent chart\<close>

lemma tail_derivative_lower_bound:
  fixes f D :: "real \<Rightarrow> real"
  assumes "s \<le> t"
    "\<And>x. x \<in> {s..t} \<Longrightarrow> (f has_real_derivative D x) (at x)"
    "\<And>x. x \<in> {s..t} \<Longrightarrow> k \<le> D x"
  shows "f s + k*(t-s) \<le> f t"
proof -
  define F where "F v = f v - k * v" for v
  have "F s \<le> F t"
  proof (rule DERIV_nonneg_imp_nondecreasing[OF assms(1)])
    fix x assume x: "s \<le> x" "x \<le> t"
    then have "x \<in> {s..t}" by simp
    then have "(F has_real_derivative D x - k) (at x)"
      using assms(2) unfolding F_def by (auto intro!: derivative_eq_intros)
    with assms(3)[OF \<open>x \<in> {s..t}\<close>] show
      "\<exists>d. (F has_real_derivative d) (at x) \<and> 0 \<le> d"
      by force
  qed
  then show ?thesis unfolding F_def by (simp add: algebra_simps)
qed

lemma stays_above_gate:
  fixes b D :: "real \<Rightarrow> real"
  assumes st: "s \<le> t" "q \<le> b s"
    and deriv: "\<And>x. s \<le> x \<Longrightarrow> x \<le> t \<Longrightarrow> (b has_real_derivative D x) (at x)"
    and gate: "\<And>x. s \<le> x \<Longrightarrow> x \<le> t \<Longrightarrow> b x = q \<Longrightarrow> 0 < D x"
  shows "q \<le> b t"
proof -
  let ?f = "\<lambda>(_::unit) x. q - b x"
  have "?f () t \<le> 0"
  proof (rule barriers[where \<phi>="?f" and \<phi>'="\<lambda>_ x. - D x" and J="{()}" and T=t and ?t0.0=s])
    show "finite {()}" by simp
  next
    fix j x assume "j \<in> {()}" "s \<le> x" "x \<le> t"
    then show "(?f j has_real_derivative - D x) (at x)"
      by (auto intro!: derivative_eq_intros deriv)
  next
    fix j assume "j \<in> {()}" then show "?f j s \<le> 0" using st by simp
  next
    fix j x assume "j \<in> {()}" "s \<le> x" "x < t" "?f j x = 0"
    then show "- D x < 0" using gate by force
  qed (use st in auto)
  then show ?thesis by simp
qed

lemma eventually_above_gate:
  fixes b D :: "real \<Rightarrow> real"
  assumes db: "\<And>x. a \<le> x \<Longrightarrow> (b has_real_derivative D x) (at x)"
    and speed: "\<And>x. a \<le> x \<Longrightarrow> b x \<le> q \<Longrightarrow> k \<le> D x"
    and k: "0 < k"
  shows "eventually (\<lambda>x. q \<le> b x) at_top"
proof -
  obtain s where s: "a \<le> s" "q \<le> b s"
  proof (rule ccontr)
    assume no: "\<not> thesis"
    have below: "\<And>v. a \<le> v \<Longrightarrow> b v \<le> q"
    proof -
      fix v assume "a \<le> v"
      with no that have "\<not> q \<le> b v" by blast
      then show "b v \<le> q" by simp
    qed
    let ?t = "a + max 1 ((q - b a + 1)/k)"
    have t: "a \<le> ?t" by simp
    have low: "b a + k*(?t - a) \<le> b ?t"
      by (rule tail_derivative_lower_bound[OF t]) (use db speed below in auto)
    have "k*((q - b a + 1)/k) \<le> k*max 1 ((q - b a + 1)/k)"
      by (rule mult_left_mono) (use k in auto)
    then have "q - b a + 1 \<le> k*max 1 ((q - b a + 1)/k)"
      using k by simp
    moreover have "b a + k*max 1 ((q - b a + 1)/k) \<le> b ?t" using low by simp
    ultimately show False using below[OF t] by linarith
  qed
  show ?thesis
    unfolding eventually_at_top_linorder
  proof (intro exI[of _ s] allI impI)
    fix t assume t: "s \<le> t"
    show "q \<le> b t"
      by (rule stays_above_gate[where b=b and D=D, OF t s(2)])
        (use db speed s k in \<open>auto intro: order_trans less_le_trans\<close>)
  qed
qed

lemma pinned_limit:
  fixes b D :: "real \<Rightarrow> real"
  assumes db: "\<And>x. x0 \<le> x \<Longrightarrow> (b has_real_derivative D x) (at x)"
    and stay: "\<And>x. x0 \<le> x \<Longrightarrow> l \<le> b x \<and> b x \<le> u"
    and rho: "l < r" "r < u"
    and left: "\<And>q. l < q \<Longrightarrow> q < r \<Longrightarrow>
      \<exists>X k. x0 \<le> X \<and> 0 < k \<and> (\<forall>x\<ge>X. b x \<le> q \<longrightarrow> k \<le> D x)"
    and right: "\<And>q. r < q \<Longrightarrow> q < u \<Longrightarrow>
      \<exists>X k. x0 \<le> X \<and> 0 < k \<and> (\<forall>x\<ge>X. q \<le> b x \<longrightarrow> k \<le> - D x)"
  shows "(b \<longlongrightarrow> r) at_top"
  unfolding tendsto_iff
proof (intro allI impI)
  fix e :: real assume e: "0 < e"
  let ?l = "(max l (r-e)+r)/2"
  let ?u = "(min u (r+e)+r)/2"
  have l: "l < ?l" "?l < r" "r-e < ?l" and u: "r < ?u" "?u < u" "?u < r+e"
    using rho e by (simp_all add: max_def min_def)
  from left[OF l(1,2)] obtain X k where X: "x0 \<le> X" "0 < k"
    "\<forall>x\<ge>X. b x \<le> ?l \<longrightarrow> k \<le> D x" by blast
  have lo: "eventually (\<lambda>x. ?l \<le> b x) at_top"
    by (rule eventually_above_gate[where a=X and k=k and D=D])
      (use X db stay in \<open>auto intro: order_trans\<close>)
  from right[OF u(1,2)] obtain Y h where Y: "x0 \<le> Y" "0 < h"
    "\<forall>x\<ge>Y. ?u \<le> b x \<longrightarrow> h \<le> - D x" by blast
  have hi: "eventually (\<lambda>x. -?u \<le> - b x) at_top"
  proof (rule eventually_above_gate[where a=Y and k=h and D="\<lambda>x. -D x"])
    fix x assume "Y \<le> x"
    then have "x0 \<le> x" using Y by linarith
    then show "((\<lambda>x. - b x) has_real_derivative - D x) (at x)"
      by (intro DERIV_minus db)
  qed (use Y stay in \<open>auto intro: order_trans\<close>)
  from lo hi show "eventually (\<lambda>x. dist (b x) r < e) at_top"
    by eventually_elim (use l u in \<open>auto simp: dist_real_def abs_less_iff\<close>)
qed

definition ascent_slope where
  "ascent_slope A B x y =
    (x * pev (pder A) y - 2 * pev (pder B) y) / (2 * (pev A y - pev B y / x))"

lemma uniform_ascent_slope:
  assumes J: "l \<le> u" and s: "s = (1::real) \<or> s = -1"
    and ap: "\<And>y. y \<in> {l..u} \<Longrightarrow> 0 < s * pev (pder A) y"
    and dp: "\<And>x y. base \<le> x \<Longrightarrow> y \<in> {l..u} \<Longrightarrow> 0 < pev A y - pev B y / x"
  obtains X where "base \<le> X"
    "\<And>x y. X \<le> x \<Longrightarrow> y \<in> {l..u} \<Longrightarrow> 1 \<le> s * ascent_slope A B x y"
proof -
  let ?J = "{l..u}"
  let ?m = "\<lambda>y. s * pev (pder A) y"
  let ?M = "\<lambda>y. 2*abs (pev (pder B) y) + 2*abs (pev A y) + 2*abs (pev B y) + 1"
  have ne: "?J \<noteq> {}" using J by simp
  have m: "continuous_on ?J ?m" and M: "continuous_on ?J ?M"
    by (intro continuous_intros continuous_at_imp_continuous_on ballI pev_cont)+
  from continuous_attains_inf[OF compact_Icc ne m] obtain p where
    p: "p \<in> ?J" "\<And>y. y \<in> ?J \<Longrightarrow> ?m p \<le> ?m y" by blast
  from continuous_attains_sup[OF compact_Icc ne M] obtain q where
    q: "q \<in> ?J" "\<And>y. y \<in> ?J \<Longrightarrow> ?M y \<le> ?M q" by blast
  let ?X = "max base (max 1 (2*?M q / ?m p))"
  show thesis
  proof (rule that[of ?X], simp)
    fix x y assume x: "?X \<le> x" and y: "y \<in> ?J"
    have x0: "base \<le> x" and x1: "1 \<le> x" and xM: "2*?M q / ?m p \<le> x"
      using x by simp_all
    have pos: "0 < ?m p" by (rule ap[OF p(1)])
    have "2*?M q \<le> x * ?m p" using xM pos by (simp add: divide_le_eq)
    also have "... \<le> x * ?m y" by (rule mult_left_mono[OF p(2)[OF y]]) (use x1 in auto)
    finally have large: "2*?M q \<le> x * ?m y" .
    have "abs (pev B y) * 1 \<le> abs (pev B y) * x"
      by (rule mult_left_mono[OF x1 abs_ge_zero])
    then have xb: "abs (pev B y / x) \<le> abs (pev B y)" using x1
      by (simp add: abs_divide divide_le_eq)
    have sb: "s * pev (pder B) y \<le> abs (pev (pder B) y)" using s by auto
    have den: "0 < 2 * (pev A y - pev B y / x)" using dp[OF x0 y] by simp
    have ab: "- (pev B y / x) \<le> abs (pev B y / x)" by (rule abs_ge_minus_self)
    have "2 * (pev A y - pev B y / x) \<le>
      s * (x * pev (pder A) y - 2 * pev (pder B) y)"
      using xb sb large q(2)[OF y] abs_ge_self[of "pev A y"] ab
      unfolding abs_mult by (simp only: algebra_simps; linarith)
    then show "1 \<le> s * ascent_slope A B x y"
      unfolding ascent_slope_def using den by (simp add: le_divide_eq)
  qed
qed

lemma strip_points_inward:
  fixes b :: "real \<Rightarrow> real"
  assumes graph: "\<And>t. x0 \<le> t \<Longrightarrow> t \<le> x \<Longrightarrow>
      (b has_real_derivative ascent_slope A B t (b t)) (at t)"
    and start: "l \<le> b x0" "b x0 \<le> u"
    and lower: "\<And>x. x0 \<le> x \<Longrightarrow> 0 < ascent_slope A B x l"
    and upper: "\<And>x. x0 \<le> x \<Longrightarrow> ascent_slope A B x u < 0"
    and x: "x0 \<le> x"
  shows "l \<le> b x" "b x \<le> u"
proof -
  show "l \<le> b x" by (rule stays_above_gate[where b=b, OF x start(1)]) (use graph lower in auto)
  have "-u \<le> -b x"
    by (rule stays_above_gate[where D="\<lambda>y. -ascent_slope A B y (b y)", OF x])
      (use start upper graph in \<open>auto intro!: DERIV_minus\<close>)
  then show "b x \<le> u" by simp
qed

theorem pinned_ascent_limit:
  fixes b :: "real \<Rightarrow> real"
  assumes graph: "\<And>x. x0 \<le> x \<Longrightarrow> (b has_real_derivative ascent_slope A B x (b x)) (at x)"
    and start: "l \<le> b x0" "b x0 \<le> u"
    and rho: "l < r" "r < u"
    and left: "\<And>y. l \<le> y \<Longrightarrow> y < r \<Longrightarrow> 0 < pev (pder A) y"
    and right: "\<And>y. r < y \<Longrightarrow> y \<le> u \<Longrightarrow> pev (pder A) y < 0"
    and dp: "\<And>x y. x0 \<le> x \<Longrightarrow> y \<in> {l..u} \<Longrightarrow> 0 < pev A y - pev B y / x"
    and lower: "\<And>x. x0 \<le> x \<Longrightarrow> 0 < ascent_slope A B x l"
    and upper: "\<And>x. x0 \<le> x \<Longrightarrow> ascent_slope A B x u < 0"
  shows "(b \<longlongrightarrow> r) at_top"
proof (rule pinned_limit[OF graph _ rho])
  have stay: "l \<le> b x" "b x \<le> u" if "x0 \<le> x" for x
    using strip_points_inward[where b=b, OF _ start lower upper that] graph by auto
  then show "l \<le> b x \<and> b x \<le> u" if "x0 \<le> x" for x using that by blast
  show "\<exists>X k. x0 \<le> X \<and> 0 < k \<and> (\<forall>x\<ge>X. b x \<le> q \<longrightarrow> k \<le> ascent_slope A B x (b x))"
    if q: "l < q" "q < r" for q
  proof -
    obtain X where X: "x0 \<le> X"
      "\<And>x y. X \<le> x \<Longrightarrow> y \<in> {l..q} \<Longrightarrow> 1 \<le> 1 * ascent_slope A B x y"
      by (rule uniform_ascent_slope[where s=1 and base=x0 and l=l and u=q and A=A and B=B])
        (use q rho dp left in auto)
    show ?thesis by (intro exI[of _ X] exI[of _ 1]) (use X stay in \<open>auto intro: order_trans\<close>)
  qed
  show "\<exists>X k. x0 \<le> X \<and> 0 < k \<and> (\<forall>x\<ge>X. q \<le> b x \<longrightarrow> k \<le> -ascent_slope A B x (b x))"
    if q: "r < q" "q < u" for q
  proof -
    obtain X where X: "x0 \<le> X"
      "\<And>x y. X \<le> x \<Longrightarrow> y \<in> {q..u} \<Longrightarrow> 1 \<le> -1 * ascent_slope A B x y"
      by (rule uniform_ascent_slope[where s="-1" and base=x0 and l=q and u=u and A=A and B=B])
        (use q rho dp right in auto)
    show ?thesis by (intro exI[of _ X] exI[of _ 1]) (use X stay in \<open>auto intro: order_trans\<close>)
  qed
qed

lemma diagonal_y_unbounded:
  fixes b :: "real \<Rightarrow> real"
  assumes graph: "\<And>x. x0 \<le> x \<Longrightarrow> (b has_real_derivative ascent_slope A B x (b x)) (at x)"
    and start: "y0 \<le> b x0"
    and ap: "\<And>y. y0 \<le> y \<Longrightarrow> 0 < pev (pder A) y"
    and dp: "\<And>x y. x0 \<le> x \<Longrightarrow> y0 \<le> y \<Longrightarrow> 0 < pev A y - pev B y / x"
    and drift: "\<And>x y. x0 \<le> x \<Longrightarrow> y0 \<le> y \<Longrightarrow> 0 < ascent_slope A B x y"
  shows "filterlim b at_top at_top"
proof (rule filterlim_at_top[THEN iffD2], intro allI)
  fix q
  have st: "y0 \<le> b x" if "x0 \<le> x" for x
    by (rule stays_above_gate[where b=b, OF that start]) (use graph drift in auto)
  obtain X where X: "x0 \<le> X"
    "\<And>x y. X \<le> x \<Longrightarrow> y \<in> {y0..max y0 q} \<Longrightarrow> 1 \<le> 1 * ascent_slope A B x y"
    by (rule uniform_ascent_slope[where s=1 and base=x0 and l=y0 and u="max y0 q" and A=A and B=B])
      (use ap dp in auto)
  show "eventually (\<lambda>x. q \<le> b x) at_top"
    by (rule eventually_above_gate[OF _ _ zero_less_one, where a=X and D="\<lambda>x. ascent_slope A B x (b x)"])
      (use graph X st in \<open>auto intro: order_trans\<close>)
qed

lemma pev_is_poly: "pev p x = poly (Poly p) x"
  by (induction p) simp_all

lemma tail_poly_ratio_zero:
  fixes p q :: "real poly"
  assumes "degree p < degree q" "filterlim b at_top at_top"
  shows "((\<lambda>x. poly p (b x) / poly q (b x)) \<longlongrightarrow> 0) at_top"
  using poly_divide_tendsto_0_at_infinity[OF assms(1)]
    filterlim_at_top_imp_at_infinity[OF assms(2)]
  by (rule filterlim_compose)

lemma diagonal_line_from_ratios:
  fixes b D e f g :: "real \<Rightarrow> real"
  assumes db: "eventually (\<lambda>x. (b has_real_derivative D x) (at x)) at_top"
    and top: "filterlim b at_top at_top"
    and d: "0 < d"
    and e: "(e \<longlongrightarrow> 0) at_top" and f: "(f \<longlongrightarrow> 0) at_top"
    and g: "(g \<longlongrightarrow> 0) at_top"
    and id: "eventually (\<lambda>x. 2 * (b x-c)*D x - 2*d*x =
      (x/(b x-c) * e x + f x)/(1-g x)) at_top"
  shows "((\<lambda>x. b x - sqrt d * x) \<longlongrightarrow> c) at_top"
proof -
  let ?v = "\<lambda>x. b x - c"
  let ?p = "\<lambda>x. (?v x)^2"
  let ?p' = "\<lambda>x. 2 * ?v x * D x"
  have dp: "eventually (\<lambda>x. (?p has_real_derivative ?p' x) (at x)) at_top"
    using db by eventually_elim (auto intro!: derivative_eq_intros)
  have h: "filterlim ?v at_top at_top"
    unfolding filterlim_at_top
  proof
    fix Z :: real
    from top have "eventually (\<lambda>x. Z+c \<le> b x) at_top" by (simp add: filterlim_at_top)
    then show "eventually (\<lambda>x. Z \<le> ?v x) at_top" by eventually_elim simp
  qed
  have inverse: "((\<lambda>x. inverse (?v x)) \<longlongrightarrow> 0) at_top"
    by (rule tendsto_inverse_0_at_top[OF h])
  have rat: "((\<lambda>x. e x * inverse (?v x) + f x/x) \<longlongrightarrow> 0) at_top"
    using tendsto_add[OF tendsto_mult[OF e inverse] real_tendsto_divide_at_top[OF f filterlim_ident]] by simp
  have den: "((\<lambda>x. 2*(1-g x)) \<longlongrightarrow> 2) at_top"
    using tendsto_mult[OF tendsto_const[of 2] tendsto_diff[OF tendsto_const[of 1] g]] by simp
  have frac: "((\<lambda>x. (e x * inverse (?v x) + f x/x)/(2*(1-g x))) \<longlongrightarrow> 0) at_top"
    using tendsto_divide[OF rat den] by simp
  have alt: "((\<lambda>x. d + (e x * inverse (?v x) + f x/x)/(2*(1-g x))) \<longlongrightarrow> d) at_top"
    using tendsto_add[OF tendsto_const[of d] frac] by simp
  have rat1: "((\<lambda>x. ?p' x / (2*x)) \<longlongrightarrow> d) at_top"
  proof (rule Lim_transform_eventually[OF alt])
    have "eventually (\<lambda>x. dist (g x) 0 < 1) at_top" using g by (simp add: tendsto_iff)
    then have one: "eventually (\<lambda>x. 1-g x \<noteq> 0) at_top"
      by eventually_elim (auto simp: dist_real_def)
    have above: "eventually (\<lambda>x. 0 < ?v x) at_top"
      using h unfolding filterlim_at_top_dense by blast
    from id eventually_gt_at_top[of "0::real"] one above show
      "eventually (\<lambda>x. d + (e x * inverse (?v x) + f x/x)/(2*(1-g x)) = ?p' x/(2*x)) at_top"
    proof eventually_elim
      fix x assume eq: "?p' x - 2*d*x = (x/?v x*e x + f x)/(1-g x)"
        and x: "0 < x" and g: "1-g x \<noteq> 0" and v: "0 < ?v x"
      let ?R = "(x/?v x*e x + f x)/(1-g x)"
      have p: "?p' x = 2*d*x + ?R" using eq by (simp only: diff_eq_eq add.commute)
      have ax: "x/?v x*e x = (e x/?v x)*x" by (simp add: mult.commute)
      have inner: "(x/?v x*e x + f x)/x = e x/?v x + f x/x"
        unfolding ax using x by (simp add: add_divide_distrib)
      have form: "?R/(2*x) = (e x/?v x + f x/x)/(2*(1-g x))"
        unfolding inner[symmetric] by (simp add: mult_ac)
      have "?p' x/(2*x) = d + ?R/(2*x)"
        unfolding p using x by (simp add: add_divide_distrib mult_ac)
      then show "d + (e x * inverse (?v x) + f x/x)/(2*(1-g x)) = ?p' x/(2*x)"
        using form by (simp only: divide_inverse mult.commute add.commute)
    qed
  qed
  have divsq: "((\<lambda>x. ?p x/x^2) \<longlongrightarrow> d) at_top"
  proof (rule lhospital_at_top_at_top[where f'="?p'" and g'="\<lambda>x. 2*x"])
    show "filterlim (\<lambda>x::real. x^2) at_top at_top"
      by (intro filterlim_pow_at_top filterlim_ident) simp
    show "eventually (\<lambda>x::real. 2*x \<noteq> 0) at_top"
      using eventually_gt_at_top[of "0::real"] by eventually_elim simp
    show "eventually (\<lambda>x. (?p has_real_derivative ?p' x) (at x)) at_top" by (rule dp)
    show "eventually (\<lambda>x::real. ((\<lambda>x. x^2) has_real_derivative 2*x) (at x)) at_top"
      by (intro always_eventually allI) (auto intro!: derivative_eq_intros)
    show "((\<lambda>x. ?p' x / (2*x)) \<longlongrightarrow> d) at_top" by (rule rat1)
  qed
  have vdiv: "((\<lambda>x. ?v x/x) \<longlongrightarrow> sqrt d) at_top"
  proof (rule Lim_transform_eventually[OF tendsto_real_sqrt[OF divsq]])
    have above: "eventually (\<lambda>x. 0 \<le> ?v x) at_top"
      by (rule h[unfolded filterlim_at_top, rule_format])
    from above eventually_gt_at_top[of "0::real"] show
      "eventually (\<lambda>x. sqrt (?p x/x^2) = ?v x/x) at_top"
      by eventually_elim (simp add: power_divide[symmetric])
  qed
  have root: "0 < sqrt d" using d by simp
  have recip: "((\<lambda>x. x/?v x) \<longlongrightarrow> inverse (sqrt d)) at_top"
    using tendsto_inverse[OF vdiv less_imp_neq[OF root, symmetric]]
    by (simp add: inverse_divide)
  have sum: "((\<lambda>x. x/?v x*e x + f x) \<longlongrightarrow> 0) at_top"
    using tendsto_add[OF tendsto_mult[OF recip e] f] by simp
  have one: "((\<lambda>x. 1-g x) \<longlongrightarrow> 1) at_top"
    using tendsto_diff[OF tendsto_const[of 1] g] by simp
  have rem: "((\<lambda>x. (x/?v x*e x + f x)/(1-g x)) \<longlongrightarrow> 0) at_top"
    using tendsto_divide[OF sum one] by simp
  have rem': "((\<lambda>x. ?p' x - 2*d*x) \<longlongrightarrow> 0) at_top"
    by (rule Lim_transform_eventually[OF rem]) (use id in \<open>auto elim!: eventually_mono\<close>)
  have q: "((\<lambda>x. (?p x-d*x^2)/x) \<longlongrightarrow> 0) at_top"
  proof (rule lhospital_at_top_at_top[where f'="\<lambda>x. ?p' x - 2*d*x" and g'="\<lambda>_. 1"])
    show "filterlim (\<lambda>x::real. x) at_top at_top" by (rule filterlim_ident)
    show "eventually (\<lambda>x::real. 1 \<noteq> (0::real)) at_top" by simp
    show "eventually (\<lambda>x. ((\<lambda>x. ?p x-d*x^2) has_real_derivative ?p' x - 2*d*x) (at x)) at_top"
      using dp
    proof eventually_elim
      fix x assume p: "(?p has_real_derivative ?p' x) (at x)"
      have q: "((\<lambda>x. d*x^2) has_real_derivative 2*d*x) (at x)"
        by (auto intro!: derivative_eq_intros simp: algebra_simps)
      show "((\<lambda>x. ?p x-d*x^2) has_real_derivative ?p' x - 2*d*x) (at x)"
        by (rule DERIV_diff[OF p q])
    qed
    show "eventually (\<lambda>x::real. ((\<lambda>x. x) has_real_derivative 1) (at x)) at_top"
      by (simp add: DERIV_ident)
    show "((\<lambda>x. (?p' x - 2*d*x)/1) \<longlongrightarrow> 0) at_top" using rem' by simp
  qed
  have bot: "((\<lambda>x. ?v x/x+sqrt d) \<longlongrightarrow> sqrt d + sqrt d) at_top"
    using tendsto_add[OF vdiv tendsto_const] by blast
  have frac: "((\<lambda>x. ((?p x-d*x^2)/x)/(?v x/x+sqrt d)) \<longlongrightarrow> 0) at_top"
    using tendsto_divide[OF q bot] root by simp
  have lim: "((\<lambda>x. c + ((?p x-d*x^2)/x)/(?v x/x+sqrt d)) \<longlongrightarrow> c) at_top"
    using tendsto_add[OF tendsto_const[of c] frac] by simp
  show ?thesis
  proof (rule Lim_transform_eventually[OF lim])
    have above: "eventually (\<lambda>x. 0 \<le> ?v x) at_top"
      by (rule h[unfolded filterlim_at_top, rule_format])
    from above eventually_gt_at_top[of "0::real"] show
      "eventually (\<lambda>x. c + ((?p x-d*x^2)/x)/(?v x/x+sqrt d) = b x - sqrt d*x) at_top"
    proof eventually_elim
      fix x assume x: "0 < x" and v: "0 \<le> ?v x"
      have "0 \<le> ?v x/x" using x v by simp
      then have nz: "?v x/x+sqrt d \<noteq> 0" using root by linarith
      have sq: "(sqrt d)^2 = d" using d by simp
      have prod: "(sqrt d*x)^2 = d*x^2" by (simp only: power_mult_distrib sq)
      have fact: "?p x - d*x^2 = (?v x - sqrt d*x) * (?v x + sqrt d*x)"
        unfolding prod[symmetric] by (simp add: power2_eq_square algebra_simps)
      have sum: "?v x/x+sqrt d = (?v x+sqrt d*x)/x"
        using x by (simp add: field_simps)
      then have sum_nz: "?v x+sqrt d*x \<noteq> 0" using nz by auto
      have cancel: "(((?v x - sqrt d*x) * (?v x + sqrt d*x))/x)/((?v x+sqrt d*x)/x) =
        ?v x - sqrt d*x"
        using sum_nz less_imp_neq[OF x, symmetric] by simp
      show "c + ((?p x-d*x^2)/x)/(?v x/x+sqrt d) = b x - sqrt d*x"
        unfolding fact sum cancel by (simp add: algebra_simps)
    qed
  qed
qed

section \<open>Executable tail checks\<close>

definition pin_strip_ok where
  "pin_strip_ok A B x lo hi l u r s rl ru \<longleftrightarrow>
    0 < x \<and> l \<le> lo \<and> lo \<le> hi \<and> hi \<le> u \<and> l < r \<and> r < s \<and> s < u \<and>
    r < rl \<and> rl \<le> ru \<and> ru < s \<and>
    0 \<le> pev (pder A) rl \<and> pev (pder A) ru \<le> 0 \<and>
    pos_on 12 A l u \<and> pos_on 12 (psub (smul x A) B) l u \<and>
    pos_on 12 (pder A) l r \<and> neg_on 12 (pder A) s u \<and>
    neg_on 12 (pder (pder A)) r s \<and>
    0 < x * pev (pder A) l - 2 * pev (pder B) l \<and>
    x * pev (pder A) u - 2 * pev (pder B) u < 0"

lemma checked_pin_geometry:
  assumes ok: "pin_strip_ok A B x lo hi l u r s rl ru"
  shows "\<And>t y. x \<le> t \<Longrightarrow> y \<in> {l..u} \<Longrightarrow> 0 < pev A y - pev B y / t"
    and "\<And>t. x \<le> t \<Longrightarrow> 0 < ascent_slope A B t l"
    and "\<And>t. x \<le> t \<Longrightarrow> ascent_slope A B t u < 0"
proof -
  let ?P = "pder A"
  from ok have x: "0 < x" and order: "l < r" "r < s" "s < u"
    and checks:
    "pos_on 12 A l u" "pos_on 12 (psub (smul x A) B) l u"
    "pos_on 12 ?P l r" "neg_on 12 ?P s u"
    "0 < x * pev ?P l - 2 * pev (pder B) l"
    "x * pev ?P u - 2 * pev (pder B) u < 0"
    by (auto simp: pin_strip_ok_def)
  show D: "0 < pev A y - pev B y / t" if t: "x \<le> t" and y: "y \<in> {l..u}" for t y
  proof -
    have "0 < pev A y" "0 < x * pev A y - pev B y"
      using y pos_on_sound[OF checks(1), of y] pos_on_sound[OF checks(2), of y] by auto
    moreover have "x * pev A y \<le> t * pev A y"
      by (rule mult_right_mono[OF t]) (use calculation in auto)
    ultimately show ?thesis using x t by (simp add: field_simps; linarith)
  qed
  show "0 < ascent_slope A B t l" if t: "x \<le> t" for t
  proof -
    have lp: "0 < pev ?P l" by (rule pos_on_sound[OF checks(3)]) (use order in auto)
    have "x * pev ?P l \<le> t * pev ?P l" by (rule mult_right_mono[OF t less_imp_le[OF lp]])
    then have pos: "0 < t * pev ?P l - 2 * pev (pder B) l" using checks(5) by linarith
    show ?thesis unfolding ascent_slope_def
      by (rule divide_pos_pos[OF pos]) (use D[OF t, of l] order in auto)
  qed
  show "ascent_slope A B t u < 0" if t: "x \<le> t" for t
  proof -
    have rp: "pev ?P u < 0" by (rule neg_on_sound[OF checks(4)]) (use order in auto)
    have "t * pev ?P u \<le> x * pev ?P u" by (rule mult_right_mono_neg[OF t less_imp_le[OF rp]])
    then have neg: "t * pev ?P u - 2 * pev (pder B) u < 0" using checks(6) by linarith
    show ?thesis unfolding ascent_slope_def
      by (rule divide_neg_pos[OF neg]) (use D[OF t, of u] order in auto)
  qed
qed

theorem checked_pin_strip:
  assumes ok: "pin_strip_ok A B x lo hi l u r s rl ru"
  shows "\<exists>!rho. rl \<le> rho \<and> rho \<le> ru \<and> pev (pder A) rho = 0"
    and "\<And>b rho. r < rho \<Longrightarrow> rho < s \<Longrightarrow> pev (pder A) rho = 0 \<Longrightarrow>
      lo \<le> b x \<Longrightarrow> b x \<le> hi \<Longrightarrow>
      (\<And>t. x \<le> t \<Longrightarrow> (b has_real_derivative ascent_slope A B t (b t)) (at t)) \<Longrightarrow>
      (b \<longlongrightarrow> rho) at_top"
proof -
  let ?P = "pder A"
  from ok have order: "l < r" "r < s" "s < u"
    "l \<le> lo" "hi \<le> u" and checks:
    "pos_on 12 ?P l r" "neg_on 12 ?P s u" "neg_on 12 (pder ?P) r s"
    by (auto simp: pin_strip_ok_def)
  from ok have narrow: "r < rl" "rl \<le> ru" "ru < s" "0 \<le> pev ?P rl" "pev ?P ru \<le> 0"
    by (auto simp: pin_strip_ok_def)
  have lp: "0 < pev ?P z" if "l \<le> z" "z \<le> r" for z
    by (rule pos_on_sound[OF checks(1) that])
  have rp: "pev ?P z < 0" if "s \<le> z" "z \<le> u" for z
    by (rule neg_on_sound[OF checks(2) that])
  have decr: "pev ?P v < pev ?P w" if "r \<le> w" "w < v" "v \<le> s" for w v
  proof (rule DERIV_neg_imp_decreasing[OF that(2)])
    fix t assume t: "w \<le> t" "t \<le> v"
    have "r \<le> t" "t \<le> s" using t that by linarith+
    from neg_on_sound[OF checks(3) this] pev_pder[of ?P t]
    show "\<exists>d. (pev ?P has_real_derivative d) (at t) \<and> d < 0" by blast
  qed
  have "\<exists>z. rl \<le> z \<and> z \<le> ru \<and> pev ?P z = 0"
    by (rule IVT2[OF narrow(5,4,2)]) (auto intro: pev_cont)
  then obtain z where z: "rl \<le> z" "z \<le> ru" "pev ?P z = 0" by blast
  show "\<exists>!rho. rl \<le> rho \<and> rho \<le> ru \<and> pev ?P rho = 0"
  proof (rule ex1I[of _ z])
    show "rl \<le> z \<and> z \<le> ru \<and> pev ?P z = 0" using z by blast
    fix y assume y: "rl \<le> y \<and> y \<le> ru \<and> pev ?P y = 0"
    have "r \<le> z" "z \<le> s" "r \<le> y" "y \<le> s" using narrow z y by linarith+
    then show "y = z" using decr[of y z] decr[of z y] z y by linarith
  qed
  fix b rho
  assume rho: "r < rho" "rho < s" "pev ?P rho = 0"
    and entry: "lo \<le> b x" "b x \<le> hi"
    and graph: "\<And>t. x \<le> t \<Longrightarrow> (b has_real_derivative ascent_slope A B t (b t)) (at t)"
  show "(b \<longlongrightarrow> rho) at_top"
  proof (rule pinned_ascent_limit[OF graph _ _ _ _ _ _ checked_pin_geometry(1)[OF ok]
        checked_pin_geometry(2)[OF ok] checked_pin_geometry(3)[OF ok]])
    show "l \<le> b x" "b x \<le> u" "l < rho" "rho < u" using order entry rho by linarith+
    show "0 < pev ?P y" if "l \<le> y" "y < rho" for y
      using that lp[of y] decr[of y rho] rho by fastforce
    show "pev ?P y < 0" if "rho < y" "y \<le> u" for y
      using that rp[of y] decr[of rho y] rho by fastforce
  qed
qed

definition diag_correction where
  "diag_correction A n c = psub (pmul [-c,1] (pder A)) (smul n A)"

definition diag_perturbation where
  "diag_perturbation B n c = psub (smul n B) (smul 2 (pmul [-c,1] (pder B)))"

definition tail_degree :: "real list \<Rightarrow> nat" where
  "tail_degree p = length (strip_while (HOL.eq 0) p) - 1"

lemma tail_degree_sound: "tail_degree p = degree (Poly p)"
  by (simp add: tail_degree_def degree_eq_length_coeffs)

definition diagonal_quadrant_ok where
  "diagonal_quadrant_ok A B x lo hi x0 y0 d c \<longleftrightarrow>
    0 < x0 \<and> x0 \<le> x \<and> y0 \<le> lo \<and> lo \<le> hi \<and> 0 < d \<and>
    ray_pos A y0 1 \<and> ray_pos (pder A) y0 1 \<and>
    ray_pos (psub (smul x0 A) (smul 2 B)) y0 1 \<and>
    ray_pos (psub (smul x0 (pder A)) (smul 4 (pder B))) y0 1 \<and>
    tail_degree B < tail_degree A \<and>
    tail_degree (pder A) < tail_degree A \<and> tail_degree (pder B) < tail_degree A \<and>
    tail_degree (pmul [-c,1] (diag_correction A (2*d) c)) < tail_degree A \<and>
    tail_degree (diag_perturbation B (2*d) c) < tail_degree A"

lemma checked_diagonal_geometry:
  assumes ok: "diagonal_quadrant_ok A B x lo hi x0 y0 d c"
  shows "\<And>y. y0 \<le> y \<Longrightarrow> 0 < pev A y"
    and "\<And>y. y0 \<le> y \<Longrightarrow> 0 < pev (pder A) y"
    and "\<And>t y. x \<le> t \<Longrightarrow> y0 \<le> y \<Longrightarrow>
      pev A y < 2 * (pev A y - pev B y / t)"
    and "\<And>t y. x \<le> t \<Longrightarrow> y0 \<le> y \<Longrightarrow> 0 < ascent_slope A B t y"
proof -
  from ok have bounds: "0 < x0" "x0 \<le> x" and rays:
    "ray_pos A y0 1" "ray_pos (pder A) y0 1"
    "ray_pos (psub (smul x0 A) (smul 2 B)) y0 1"
    "ray_pos (psub (smul x0 (pder A)) (smul 4 (pder B))) y0 1"
    by (auto simp: diagonal_quadrant_ok_def)
  show A: "0 < pev A y" and Ap: "0 < pev (pder A) y" if "y0 \<le> y" for y
    using ray_pos_sound[OF rays(1), of "y-y0"]
      ray_pos_sound[OF rays(2), of "y-y0"] that by auto
  have product: "2 * pev B y < t * pev A y"
    "4 * pev (pder B) y < t * pev (pder A) y" if t: "x \<le> t" and y: "y0 \<le> y" for t y
  proof -
    have low: "x0 \<le> t" using bounds t by linarith
    have "2 * pev B y < x0 * pev A y" "4 * pev (pder B) y < x0 * pev (pder A) y"
      using ray_pos_sound[OF rays(3), of "y-y0"]
        ray_pos_sound[OF rays(4), of "y-y0"] y by auto
    then show "2 * pev B y < t * pev A y" "4 * pev (pder B) y < t * pev (pder A) y"
      using mult_right_mono[OF low less_imp_le[OF A[OF y]]]
        mult_right_mono[OF low less_imp_le[OF Ap[OF y]]] by linarith+
  qed
  show den: "pev A y < 2 * (pev A y - pev B y / t)" and drift: "0 < ascent_slope A B t y"
    if t: "x \<le> t" and y: "y0 \<le> y" for t y
  proof -
    have tpos: "0 < t" using bounds t by linarith
    show den: "pev A y < 2 * (pev A y - pev B y / t)"
      using product(1)[OF t y] tpos by (simp add: field_simps; linarith)
    have "0 < t * pev (pder A) y" by (rule mult_pos_pos[OF tpos Ap[OF y]])
    with product(2)[OF t y] have "0 < t * pev (pder A) y - 2 * pev (pder B) y" by linarith
    then show "0 < ascent_slope A B t y" unfolding ascent_slope_def
      using den A[OF y] by (intro divide_pos_pos) linarith+
  qed
qed

theorem checked_diagonal_quadrant:
  assumes ok: "diagonal_quadrant_ok A B x lo hi x0 y0 d c"
    and st: "lo \<le> b x"
    and graph: "\<And>t. x \<le> t \<Longrightarrow> (b has_real_derivative ascent_slope A B t (b t)) (at t)"
  shows "filterlim b at_top at_top" "((\<lambda>t. b t - sqrt d * t) \<longlongrightarrow> c) at_top"
proof -
  let ?P = "diag_correction A (2*d) c"
  let ?Q = "diag_perturbation B (2*d) c"
  let ?R = "pmul [-c,1] ?P"
  from ok have bounds: "0 < x0" "x0 \<le> x" "y0 \<le> lo" "0 < d"
    and deg: "degree (Poly B) < degree (Poly A)" "degree (Poly ?R) < degree (Poly A)"
      "degree (Poly ?Q) < degree (Poly A)"
    by (auto simp: diagonal_quadrant_ok_def tail_degree_sound)
  note A = checked_diagonal_geometry(1)[OF ok]
  note Ap = checked_diagonal_geometry(2)[OF ok]
  note drift = checked_diagonal_geometry(4)[OF ok]
  have den: "0 < pev A y - pev B y / t" if "x \<le> t" "y0 \<le> y" for t y
    using less_trans[OF A[OF that(2)] checked_diagonal_geometry(3)[OF ok that]] by simp
  have st0: "y0 \<le> b x" using bounds st by linarith
  show top: "filterlim b at_top at_top" by (rule diagonal_y_unbounded[OF graph st0 Ap den drift])
  let ?e = "\<lambda>t. pev ?R (b t) / pev A (b t)"
  let ?f = "\<lambda>t. pev ?Q (b t) / pev A (b t)"
  let ?g = "\<lambda>t. pev B (b t) / pev A (b t) / t"
  have e: "(?e \<longlongrightarrow> 0) at_top"
    unfolding pev_is_poly by (rule tail_poly_ratio_zero[OF deg(2) top])
  have f: "(?f \<longlongrightarrow> 0) at_top"
    unfolding pev_is_poly by (rule tail_poly_ratio_zero[OF deg(3) top])
  have g: "(?g \<longlongrightarrow> 0) at_top" unfolding pev_is_poly
    by (rule real_tendsto_divide_at_top[OF tail_poly_ratio_zero[OF deg(1) top] filterlim_ident])
  have db: "eventually (\<lambda>t. (b has_real_derivative ascent_slope A B t (b t)) (at t)) at_top"
    using eventually_ge_at_top[of x] by eventually_elim (rule graph)
  have above: "eventually (\<lambda>t. max y0 (c+1) \<le> b t) at_top"
    using top unfolding filterlim_at_top by blast
  have id: "eventually (\<lambda>t. 2 * (b t-c)*ascent_slope A B t (b t) - 2*d*t =
      (t/(b t-c) * ?e t + ?f t)/(1-?g t)) at_top"
    using above eventually_ge_at_top[of x]
  proof eventually_elim
    fix t assume "max y0 (c+1) \<le> b t" "x \<le> t"
    then have "0 < t" "b t-c \<noteq> 0" and A: "0 < pev A (b t)"
      and D: "0 < pev A (b t) - pev B (b t)/t"
      using bounds A[of "b t"] den[of t "b t"] by auto
    let ?den = "pev A (b t) - pev B (b t)/t"
    have G: "1 - ?g t = ?den/pev A (b t)"
      using A by (simp add: field_simps)
    have E: "t/(b t-c) * ?e t + ?f t =
      (t * pev ?P (b t) + pev ?Q (b t)) / pev A (b t)"
      using A \<open>b t-c \<noteq> 0\<close> by (simp add: field_simps)
    have right: "(t/(b t-c) * ?e t + ?f t)/(1-?g t) =
      (t * pev ?P (b t) + pev ?Q (b t)) / ?den"
      unfolding G E using A D by (simp add: divide_divide_eq_left)
    have num: "(b t-c)*(t * pev (pder A) (b t) - 2 * pev (pder B) (b t)) - 2*d*t*?den =
      t * pev ?P (b t) + pev ?Q (b t)"
      unfolding diag_correction_def diag_perturbation_def
      using \<open>0 < t\<close> by (simp add: field_simps)
    have nz: "?den \<noteq> 0" using D by simp
    let ?K = "t * pev (pder A) (b t) - 2 * pev (pder B) (b t)"
    have scaled: "2 * (b t-c)*ascent_slope A B t (b t) = (b t-c)*?K/?den"
    proof -
      have "2 * (b t-c)*ascent_slope A B t (b t) = (2*((b t-c)*?K))/(2*?den)"
        unfolding ascent_slope_def by (simp only: times_divide_eq_right mult.assoc)
      also have "... = (b t-c)*?K/?den"
        by (rule mult_divide_mult_cancel_left) simp
      finally show ?thesis .
    qed
    have cancel: "(2*d*t*?den)/?den = 2*d*t" using nz by simp
    show "2 * (b t-c)*ascent_slope A B t (b t) - 2*d*t =
      (t/(b t-c) * ?e t + ?f t)/(1-?g t)"
      unfolding scaled right num[symmetric] using cancel
      by (simp only: diff_divide_distrib)
  qed
  show "((\<lambda>t. b t - sqrt d * t) \<longlongrightarrow> c) at_top"
    by (rule diagonal_line_from_ratios[OF db top bounds(4) e f g id])
qed

end
