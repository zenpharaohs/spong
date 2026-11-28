theory Stable_Continuation
  imports Spong_Residual_Replay.Stable_Infinity
begin

section \<open>The regular ascent graph chart\<close>

type_synonym tail_point = "real \<times> real"

definition chart_den :: "real list \<Rightarrow> real list \<Rightarrow> tail_point \<Rightarrow> real" where
  "chart_den A B z = fst z * pev A (snd z) - pev B (snd z)"

definition chart_num :: "real list \<Rightarrow> real list \<Rightarrow> tail_point \<Rightarrow> real" where
  "chart_num A B z = (fst z)^2 * pev (pder A) (snd z) - 2 * fst z * pev (pder B) (snd z)"

definition chart_domain where
  "chart_domain A B = {z. 0 < fst z \<and> 0 < chart_den A B z}"

definition chart_field where
  "chart_field A B z = (1::real, chart_num A B z / (2*chart_den A B z))"

lemma chart_slope:
  assumes "0 < fst z"
  shows "snd (chart_field A B z) = ascent_slope A B (fst z) (snd z)"
  using assms unfolding chart_field_def chart_num_def chart_den_def ascent_slope_def
  by (simp add: field_simps power2_eq_square)

lemma chart_pev_derivative:
  "((\<lambda>z. pev p (snd z)) has_derivative (\<lambda>h. pev (pder p) (snd z) * snd h))
    (at (z::tail_point))"
proof -
  have pd: "(pev p has_derivative ((*) (pev (pder p) (snd z)))) (at (snd z))"
    using pev_pder[of p "snd z"] by (simp add: has_field_derivative_def)
  show ?thesis using has_derivative_compose[OF has_derivative_snd[OF has_derivative_ident] pd]
    by simp
qed

lemma chart_pev_continuous [continuous_intros]:
  "continuous_on S (\<lambda>z::tail_point. pev p (snd z))"
  by (rule continuous_on_compose2[where f=snd and t=UNIV])
    (auto intro: continuous_at_imp_continuous_on pev_cont continuous_intros)

definition chart_dnum where
  "chart_dnum A B z h =
    2 * fst z * fst h * pev (pder A) (snd z) +
    (fst z)^2 * pev (pder (pder A)) (snd z) * snd h -
    2 * fst h * pev (pder B) (snd z) -
    2 * fst z * pev (pder (pder B)) (snd z) * snd h"

definition chart_dden where
  "chart_dden A B z h =
    fst h * pev A (snd z) + fst z * pev (pder A) (snd z) * snd h -
    pev (pder B) (snd z) * snd h"

definition chart_dfield where
  "chart_dfield A B z h = (0::real,
    (chart_dnum A B z h * (2 * chart_den A B z) - chart_num A B z * (2 * chart_dden A B z h)) /
    (2 * chart_den A B z)^2)"

lemma chart_field_derivative:
  assumes "z \<in> chart_domain A B"
  shows "(chart_field A B has_derivative chart_dfield A B z) (at z)"
proof -
  have den: "(chart_den A B has_derivative chart_dden A B z) (at z)"
    unfolding chart_den_def chart_dden_def
    by (auto intro!: derivative_eq_intros chart_pev_derivative simp: algebra_simps)
  have num: "(chart_num A B has_derivative chart_dnum A B z) (at z)"
    unfolding chart_num_def chart_dnum_def
    by (auto intro!: derivative_eq_intros chart_pev_derivative simp: algebra_simps power2_eq_square)
  have nz: "chart_den A B z \<noteq> 0" using assms by (auto simp: chart_domain_def)
  show ?thesis unfolding chart_field_def chart_dfield_def
    using nz by (auto intro!: derivative_eq_intros den num simp: algebra_simps power2_eq_square)
qed

lemma chart_domain_open: "open (chart_domain A B)"
  unfolding chart_domain_def chart_den_def
  by (intro open_Collect_conj open_Collect_less continuous_intros)

lemma chart_dfield_continuous:
  "continuous_on (chart_domain A B) (\<lambda>z. Blinfun (chart_dfield A B z))"
proof (rule continuous_on_blinfun_componentwise)
  fix i :: tail_point assume "i \<in> Basis"
  have lin: "blinfun_apply (Blinfun (chart_dfield A B z)) = chart_dfield A B z"
    if "z \<in> chart_domain A B" for z
    by (rule bounded_linear_Blinfun_apply[OF has_derivative_bounded_linear[OF chart_field_derivative[OF that]]])
  show "continuous_on (chart_domain A B) (\<lambda>z. Blinfun (chart_dfield A B z) i)"
  proof (rule continuous_on_cong[OF refl, THEN iffD2])
    show "Blinfun (chart_dfield A B z) i = chart_dfield A B z i"
      if "z \<in> chart_domain A B" for z using lin[OF that] by simp
    show "continuous_on (chart_domain A B) (\<lambda>z. chart_dfield A B z i)"
      unfolding chart_dfield_def chart_dnum_def chart_dden_def chart_num_def chart_den_def
      by (intro continuous_intros) (auto simp: chart_domain_def chart_den_def)
  qed
qed

lemma ascent_chart_ll: "ll_on_open UNIV (\<lambda>_. chart_field A B) (chart_domain A B)"
proof unfold_locales
  show "is_interval (UNIV::real set)" by simp
  show "local_lipschitz (UNIV::real set) (chart_domain A B) (\<lambda>_. chart_field A B)"
  proof (rule c1_implies_local_lipschitz[where f'="\<lambda>(t,z). Blinfun (chart_dfield A B z)"])
    fix t :: real and z assume "t \<in> UNIV" and z: "z \<in> chart_domain A B"
    show "(chart_field A B has_derivative blinfun_apply ((\<lambda>(t,z). Blinfun (chart_dfield A B z)) (t,z))) (at z)"
      using chart_field_derivative[OF z]
      by (simp add: bounded_linear_Blinfun_apply has_derivative_bounded_linear)
  next
    show "continuous_on ((UNIV::real set) \<times> chart_domain A B) (\<lambda>(t,z). Blinfun (chart_dfield A B z))"
      unfolding split_beta'
      by (rule continuous_on_compose2[where f=snd and t="chart_domain A B"])
        (rule chart_dfield_continuous, rule continuous_on_snd[OF continuous_on_id], auto)
  next
    show "open (UNIV::real set)" by simp
    show "open (chart_domain A B)" by (rule chart_domain_open)
  qed
  show "continuous_on (UNIV::real set) (\<lambda>t. chart_field A B z)" for z by simp
  show "open (UNIV::real set)" by simp
  show "open (chart_domain A B)" by (rule chart_domain_open)
qed

section \<open>Continuation in an invariant region\<close>

text \<open>
  The first coordinate of the regular chart advances at unit speed. On every
  finite interval of that coordinate the slope bound and the invariant region
  keep the flow in a compact subset of the open chart domain.
\<close>

theorem ascent_graph_continues:
  fixes A B :: "real list" and J :: "real set"
  assumes start: "0 < a" "y \<in> J"
    and closed: "closed J"
    and lower: "\<And>v. v \<in> J \<Longrightarrow> l \<le> v"
    and regular: "\<And>t v. a \<le> t \<Longrightarrow> v \<in> J \<Longrightarrow> 0 < chart_den A B (t,v)"
    and invariant:
      "\<And>b T. a \<le> T \<Longrightarrow> b a = y \<Longrightarrow>
        (\<And>t. t \<in> {a..T} \<Longrightarrow>
          (b has_real_derivative ascent_slope A B t (b t)) (at t)) \<Longrightarrow>
        b T \<in> J"
    and bound: "\<And>T. a \<le> T \<Longrightarrow> \<exists>M\<ge>0.
      \<forall>t\<in>{a..T}. \<forall>v\<in>J. ascent_slope A B t v \<le> M"
  shows "\<exists>b. b a = y \<and> (\<forall>t\<ge>a. b t \<in> J \<and>
    (b has_real_derivative ascent_slope A B t (b t)) (at t))"
proof -
  interpret chart: ll_on_open UNIV "\<lambda>_. chart_field A B" "chart_domain A B"
    by (rule ascent_chart_ll)
  let ?z = "(a,y)"
  let ?f = "chart.flow a ?z"
  let ?E = "chart.existence_ivl a ?z"
  let ?b = "\<lambda>t. snd (?f t)"
  have domain: "?z \<in> chart_domain A B"
    using start regular[OF order_refl start(2)] by (simp add: chart_domain_def)
  have aE: "a \<in> ?E" using domain by (simp add: chart.existence_ivl_initial_time)
  have init: "?f a = ?z" using domain by (simp add: chart.flow_initial_time)
  have fst_der: "((\<lambda>t. fst (?f t)) has_real_derivative 1) (at t)"
    and snd_der: "(?b has_real_derivative snd (chart_field A B (?f t))) (at t)"
    if "t \<in> ?E" for t
  proof -
    have d: "(?f has_derivative (\<lambda>i. i *\<^sub>R chart_field A B (?f t))) (at t)"
      by (rule chart.flow_has_derivative[OF that])
    have df: "(fst has_derivative fst) (at (?f t))"
      by (rule bounded_linear.has_derivative[OF bounded_linear_fst has_derivative_ident])
    have ds: "(snd has_derivative snd) (at (?f t))"
      by (rule bounded_linear.has_derivative[OF bounded_linear_snd has_derivative_ident])
    have one: "fst (chart_field A B (?f t)) = 1" by (simp add: chart_field_def)
    show "((\<lambda>t. fst (?f t)) has_real_derivative 1) (at t)"
      using has_derivative_compose[OF d df]
      by (simp add: has_field_derivative_def one mult_1_left[abs_def])
    show "(?b has_real_derivative snd (chart_field A B (?f t))) (at t)"
    proof -
      have eq: "(\<lambda>i::real. i * snd (chart_field A B (?f t))) =
          (*) (snd (chart_field A B (?f t)))"
        by (rule ext) (simp add: mult.commute)
      show ?thesis using has_derivative_compose[OF d ds]
        by (simp add: has_field_derivative_def eq)
    qed
  qed
  have segment: "{a..t} \<subseteq> ?E" if "a \<le> t" "t \<in> ?E" for t
    using chart.closed_segment_subset_existence_ivl[OF that(2)] that
    by (simp add: closed_segment_eq_real_ivl)
  have position: "fst (?f t) = t" if t: "a \<le> t" "t \<in> ?E" for t
  proof -
    have der: "\<And>s. s \<in> {a..t} \<Longrightarrow>
      ((\<lambda>s. fst (?f s) - s) has_real_derivative 0) (at s)"
      using fst_der segment[OF t] by (auto intro!: derivative_eq_intros)
    have ge: "fst (?f a) - a \<le> fst (?f t) - t"
      using tail_derivative_lower_bound[OF t(1) der, of 0] by simp
    have le: "-(fst (?f a) - a) \<le> -(fst (?f t) - t)"
    proof -
      have neg: "((\<lambda>s. -(fst (?f s) - s)) has_real_derivative 0) (at s)"
        if "s \<in> {a..t}" for s using DERIV_minus[OF der[OF that]] by simp
      show ?thesis using tail_derivative_lower_bound[OF t(1) neg, of 0] by simp
    qed
    have "fst (?f t) - t = fst (?f a) - a" using ge le by linarith
    then show ?thesis by (simp add: init)
  qed
  have graph: "(?b has_real_derivative ascent_slope A B t (?b t)) (at t)"
    if t: "a \<le> t" "t \<in> ?E" for t
  proof -
    have "0 < fst (?f t)" using start t position[OF t] by simp
    from snd_der[OF t(2)] chart_slope[OF this, of A B] position[OF t] show ?thesis by simp
  qed
  have stay: "?b t \<in> J" if t: "a \<le> t" "t \<in> ?E" for t
    by (rule invariant[OF t(1)]) (use init graph segment[OF t] in auto)
  have complete: "T \<in> ?E" if T: "a \<le> T" for T
  proof -
    from bound[OF T] obtain M where M: "0 \<le> M"
      "\<And>t v. t \<in> {a..T} \<Longrightarrow> v \<in> J \<Longrightarrow> ascent_slope A B t v \<le> M" by blast
    let ?K = "{a..T} \<times> (J \<inter> {l..y + M*(T-a)})"
    have seg: "{a..T} \<subseteq> ?E"
    proof (rule chart.subset_mem_compact_implies_subset_existence_interval[where K="?K"])
      show "a \<in> {a..T}" "is_interval {a..T}" "{a..T} \<subseteq> UNIV"
        using T by (auto intro: is_interval_cc)
      show "?z \<in> chart_domain A B" by (rule domain)
    next
      fix t assume t: "t \<in> {a..T}" "t \<in> ?E"
      then have at: "a \<le> t" "t \<le> T" by simp_all
      have part: "\<And>s. s \<in> {a..t} \<Longrightarrow> s \<in> ?E"
        using segment[OF at(1) t(2)] by blast
      have q: "- ?b a + (-M)*(t-a) \<le> - ?b t"
        by (rule tail_derivative_lower_bound[OF at(1), where D="\<lambda>s. -ascent_slope A B s (?b s)"])
          (use M at part stay graph in \<open>auto intro!: DERIV_minus\<close>)
      have "M*(t-a) \<le> M*(T-a)" using at M(1) by (intro mult_left_mono) simp_all
      then have upper: "?b t \<le> y + M*(T-a)" using q init by (simp add: algebra_simps; linarith)
      have mem: "?b t \<in> J" by (rule stay[OF at(1) t(2)])
      have "fst (?f t) \<in> {a..T}" using at position[OF at(1) t(2)] by simp
      moreover have "?b t \<in> J \<inter> {l..y + M*(T-a)}" using mem lower[OF mem] upper by simp
      ultimately show "?f t \<in> ?K" by (simp add: mem_Times_iff)
    next
      have "compact ({l..y + M*(T-a)} \<inter> J)"
        by (rule compact_Int_closed[OF compact_Icc closed])
      then show "compact ?K" by (simp add: Int_commute compact_Times)
      show "?K \<subseteq> chart_domain A B"
        unfolding chart_domain_def using start regular by fastforce
    qed
    then show ?thesis using T by auto
  qed
  show ?thesis
    by (intro exI[of _ ?b] conjI allI impI) (use init graph stay complete in auto)
qed

lemma chart_den_positive:
  assumes t: "0 < t" and D: "0 < pev A y - pev B y / t"
  shows "0 < chart_den A B (t,y)"
proof -
  have "chart_den A B (t,y) = t * (pev A y - pev B y / t)"
    using t by (simp add: chart_den_def algebra_simps)
  then show ?thesis using mult_pos_pos[OF t D] by simp
qed

lemma chart_slope_box_bound:
  assumes box: "a \<le> T" "l \<le> u"
    and domain: "{a..T} \<times> {l..u} \<subseteq> chart_domain A B"
  shows "\<exists>M\<ge>0. \<forall>t\<in>{a..T}. \<forall>y\<in>{l..u}. ascent_slope A B t y \<le> M"
proof -
  let ?K = "{a..T} \<times> {l..u}"
  have cont: "continuous_on ?K (\<lambda>z. snd (chart_field A B z))"
    by (intro continuous_on_snd continuous_at_imp_continuous_on ballI has_derivative_continuous)
      (use domain in \<open>auto intro!: chart_field_derivative\<close>)
  have K: "compact ?K" "?K \<noteq> {}" using box by (auto intro!: compact_Times compact_Icc)
  from continuous_attains_sup[OF K cont] obtain z where z: "z \<in> ?K"
    "\<And>u. u \<in> ?K \<Longrightarrow> snd (chart_field A B u) \<le> snd (chart_field A B z)" by blast
  let ?M = "max 0 (snd (chart_field A B z))"
  show ?thesis
  proof (intro exI[of _ ?M] conjI ballI)
    show "0 \<le> ?M" by simp
    fix t y assume t: "t \<in> {a..T}" and y: "y \<in> {l..u}"
    then have inK: "(t,y) \<in> ?K" by simp
    have "0 < fst (t,y)" using subsetD[OF domain inK] by (simp add: chart_domain_def)
    with z(2)[OF inK] show "ascent_slope A B t y \<le> ?M" by (simp add: chart_slope)
  qed
qed

theorem continued_pin_strip:
  assumes ok: "pin_strip_ok A B x lo hi l u r s rl ru"
    and entry: "lo \<le> y" "y \<le> hi"
  shows "\<exists>rho b. rl \<le> rho \<and> rho \<le> ru \<and> pev (pder A) rho = 0 \<and> b x = y \<and>
    (\<forall>t\<ge>x. b t \<in> {l..u} \<and>
      (b has_real_derivative ascent_slope A B t (b t)) (at t)) \<and> (b \<longlongrightarrow> rho) at_top"
proof -
  from ok have x: "0 < x" and edges: "l \<le> lo" "hi \<le> u" "l \<le> u" "r < rl" "ru < s"
    by (auto simp: pin_strip_ok_def)
  have y: "y \<in> {l..u}" using edges entry by auto
  note D = checked_pin_geometry(1)[OF ok]
  note low = checked_pin_geometry(2)[OF ok]
  note high = checked_pin_geometry(3)[OF ok]
  have reg: "0 < chart_den A B (t,v)" if "x \<le> t" "v \<in> {l..u}" for t v
    by (rule chart_den_positive[OF _ D[OF that]]) (use x that in auto)
  have "\<exists>b. b x = y \<and> (\<forall>t\<ge>x. b t \<in> {l..u} \<and>
      (b has_real_derivative ascent_slope A B t (b t)) (at t))"
  proof (rule ascent_graph_continues[OF x y _ _ reg, where l=l])
    show "closed {l..u}" by simp
    show "l \<le> v" if "v \<in> {l..u}" for v using that by simp
    fix b T assume T: "x \<le> T" and start: "b x = y"
      and graph: "\<And>t. t \<in> {x..T} \<Longrightarrow>
        (b has_real_derivative ascent_slope A B t (b t)) (at t)"
    have y': "l \<le> b x" "b x \<le> u" using start y by simp_all
    from strip_points_inward[where b=b, OF _ y' low high T] graph
    show "b T \<in> {l..u}" by auto
  next
    fix T assume T: "x \<le> T"
    have domain: "{x..T} \<times> {l..u} \<subseteq> chart_domain A B"
      unfolding chart_domain_def using x reg by fastforce
    show "\<exists>M\<ge>0. \<forall>t\<in>{x..T}. \<forall>v\<in>{l..u}. ascent_slope A B t v \<le> M"
      by (rule chart_slope_box_bound[OF T edges(3) domain])
  qed
  then obtain b where b: "b x = y"
    "\<forall>t\<ge>x. b t \<in> {l..u} \<and> (b has_real_derivative ascent_slope A B t (b t)) (at t)" by blast
  from checked_pin_strip(1)[OF ok] obtain rho where rho:
    "rl \<le> rho" "rho \<le> ru" "pev (pder A) rho = 0" by blast
  have "(b \<longlongrightarrow> rho) at_top"
    by (rule checked_pin_strip(2)[OF ok _ _ rho(3), where b=b])
      (use b entry rho edges in auto)
  with b rho show ?thesis by blast
qed

lemma bounded_tail_ratio:
  assumes d: "degree (Poly P) < degree (Poly A)"
    and A: "\<And>v. l \<le> v \<Longrightarrow> 0 < pev A v"
  shows "\<exists>M\<ge>0. \<forall>v\<ge>l. abs (pev P v / pev A v) \<le> M"
proof -
  let ?f = "\<lambda>v. abs (pev P v / pev A v)"
  have lim: "((\<lambda>v. pev P v / pev A v) \<longlongrightarrow> 0) at_top"
    unfolding pev_is_poly by (rule tail_poly_ratio_zero[OF d filterlim_ident])
  from lim have "eventually (\<lambda>v. ?f v < 1) at_top" by (simp add: tendsto_iff dist_real_def)
  then obtain U where U: "\<And>v. U \<le> v \<Longrightarrow> ?f v < 1"
    unfolding eventually_at_top_linorder by blast
  let ?J = "{l..max l U}"
  have nz: "\<forall>v\<in>?J. pev A v \<noteq> 0"
  proof
    fix v assume "v \<in> ?J"
    then have "l \<le> v" by simp
    then show "pev A v \<noteq> 0" using A by fastforce
  qed
  have ratio: "continuous_on ?J (\<lambda>v. pev P v / pev A v)"
    by (rule continuous_on_divide) (use nz in \<open>auto intro: continuous_at_imp_continuous_on pev_cont\<close>)
  have cont: "continuous_on ?J ?f" by (intro continuous_intros ratio)
  have J: "compact ?J" "?J \<noteq> {}" by simp_all
  from continuous_attains_sup[OF J cont] obtain z where z:
    "\<And>v. v \<in> ?J \<Longrightarrow> ?f v \<le> ?f z" by blast
  show ?thesis
  proof (intro exI[of _ "max 1 (?f z)"] conjI allI impI)
    show "0 \<le> max 1 (?f z)" by simp
    fix v assume v: "l \<le> v"
    show "?f v \<le> max 1 (?f z)"
    proof (cases "U \<le> v")
      case True
      then show ?thesis using U[of v] by simp
    next
      case False
      then have "v \<in> ?J" using v by simp
      then show ?thesis using z[of v] by simp
    qed
  qed
qed

lemma diagonal_slope_bound:
  assumes ok: "diagonal_quadrant_ok A B x lo hi x0 y0 d c" and T: "x \<le> T"
  shows "\<exists>M\<ge>0. \<forall>t\<in>{x..T}. \<forall>v\<in>{y0..}. ascent_slope A B t v \<le> M"
proof -
  note A = checked_diagonal_geometry(1)[OF ok]
  note den = checked_diagonal_geometry(3)[OF ok]
  note drift = checked_diagonal_geometry(4)[OF ok]
  from ok have x: "0 < x" and deg:
    "degree (Poly (pder A)) < degree (Poly A)" "degree (Poly (pder B)) < degree (Poly A)"
    by (auto simp: diagonal_quadrant_ok_def tail_degree_sound)
  from bounded_tail_ratio[OF deg(1) A] obtain P where
    P: "0 \<le> P" "\<And>v. y0 \<le> v \<Longrightarrow> abs (pev (pder A) v / pev A v) \<le> P" by blast
  from bounded_tail_ratio[OF deg(2) A] obtain Q where
    Q: "0 \<le> Q" "\<And>v. y0 \<le> v \<Longrightarrow> abs (pev (pder B) v / pev A v) \<le> Q" by blast
  show ?thesis
  proof (intro exI[of _ "T*P + 2*Q"] conjI ballI)
    show "0 \<le> T*P + 2*Q" using x T P(1) Q(1) by (intro add_nonneg_nonneg mult_nonneg_nonneg) auto
    fix t v assume t: "t \<in> {x..T}" and v: "v \<in> {y0..}"
    then have tv: "x \<le> t" "t \<le> T" "y0 \<le> v" by simp_all
    let ?n = "t * pev (pder A) v - 2 * pev (pder B) v"
    let ?d = "2 * (pev A v - pev B v / t)"
    have p: "0 < pev A v" "pev A v < ?d" using A[OF tv(3)] den[OF tv(1,3)] by auto
    have "0 < ?n / ?d" using drift[OF tv(1,3)] by (simp add: ascent_slope_def)
    then have n: "0 \<le> ?n" using p by (simp add: zero_less_divide_iff)
    have "ascent_slope A B t v \<le> ?n / pev A v"
      unfolding ascent_slope_def by (rule divide_left_mono)
        (use n p in \<open>auto intro: mult_pos_pos\<close>)
    also have "... = t*(pev (pder A) v / pev A v) - 2*(pev (pder B) v / pev A v)"
      by (simp add: diff_divide_distrib)
    also have "... \<le> t*P + 2*Q"
    proof -
      have "t*(pev (pder A) v / pev A v) \<le> t*P"
        by (rule mult_left_mono[OF order_trans[OF abs_ge_self P(2)[OF tv(3)]]])
          (use x tv(1) in auto)
      moreover have "- (pev (pder B) v / pev A v) \<le> Q"
        using abs_ge_minus_self Q(2)[OF tv(3)] by (meson order_trans)
      ultimately show ?thesis by linarith
    qed
    also have "... \<le> T*P + 2*Q" using mult_right_mono[OF tv(2) P(1)] by simp
    finally show "ascent_slope A B t v \<le> T*P + 2*Q" .
  qed
qed

theorem continued_diagonal_quadrant:
  assumes ok: "diagonal_quadrant_ok A B x lo hi x0 y0 d c"
    and entry: "lo \<le> y" "y \<le> hi"
  shows "\<exists>b. b x = y \<and> (\<forall>t\<ge>x. y0 \<le> b t \<and>
    (b has_real_derivative ascent_slope A B t (b t)) (at t)) \<and>
    filterlim b at_top at_top \<and> ((\<lambda>t. b t - sqrt d * t) \<longlongrightarrow> c) at_top"
proof -
  from ok have x: "0 < x" and lo: "y0 \<le> lo" by (auto simp: diagonal_quadrant_ok_def)
  have y: "y \<in> {y0..}" using lo entry by simp
  note drift = checked_diagonal_geometry(4)[OF ok]
  have reg: "0 < chart_den A B (t,v)" if t: "x \<le> t" and v: "v \<in> {y0..}" for t v
  proof -
    have v': "y0 \<le> v" using v by simp
    have "0 < 2 * (pev A v - pev B v / t)"
      by (rule less_trans[OF checked_diagonal_geometry(1)[OF ok v']
          checked_diagonal_geometry(3)[OF ok t v']])
    then have "0 < pev A v - pev B v / t" by simp
    then show ?thesis by (rule chart_den_positive[rotated]) (use x t in auto)
  qed
  have "\<exists>b. b x = y \<and> (\<forall>t\<ge>x. b t \<in> {y0..} \<and>
      (b has_real_derivative ascent_slope A B t (b t)) (at t))"
  proof (rule ascent_graph_continues[OF x y _ _ reg _ diagonal_slope_bound[OF ok], where l=y0])
    show "closed {y0..}" by simp
    show "y0 \<le> v" if "v \<in> {y0..}" for v using that by simp
    fix b T assume T: "x \<le> T" and start: "b x = y"
      and graph: "\<And>t. t \<in> {x..T} \<Longrightarrow>
        (b has_real_derivative ascent_slope A B t (b t)) (at t)"
    have "y0 \<le> b T"
      by (rule stays_above_gate[where b=b and D="\<lambda>t. ascent_slope A B t (b t)", OF T])
        (use y start graph drift in auto)
    then show "b T \<in> {y0..}" by simp
  qed
  then obtain b where b: "b x = y"
    "\<forall>t\<ge>x. b t \<in> {y0..} \<and> (b has_real_derivative ascent_slope A B t (b t)) (at t)" by blast
  have g: "(b has_real_derivative ascent_slope A B t (b t)) (at t)" if "x \<le> t" for t
    using b(2) that by blast
  have "lo \<le> b x" using b entry by simp
  from checked_diagonal_quadrant[OF ok this g] b show ?thesis by auto
qed

end
