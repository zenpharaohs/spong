theory Downhill_Escape
  imports Stable_Scaled_Fences
begin

context model
begin

lemma flow_loss_decreases:
  assumes "{s..t} \<subseteq> gradient.existence_ivl 0 z" "s \<le> t"
  shows "L (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t)) \<le>
    L (fst (gradient.flow 0 z s)) (snd (gradient.flow 0 z s))"
proof (rule DERIV_nonpos_imp_nonincreasing[OF assms(2)])
  fix x assume "s \<le> x" "x \<le> t"
  then have x: "x \<in> {s..t}" by simp
  from dissipation[OF gradient_flow_orbit[OF assms(1)] x]
  show "\<exists>d. ((\<lambda>r. L (fst (gradient.flow 0 z r)) (snd (gradient.flow 0 z r))) has_real_derivative d) (at x) \<and> d \<le> 0"
    by (auto simp: neg_le_iff_le)
qed

lemma amplitude_below_roof:
  assumes A: "0 < pev pA b" and L: "L a b \<le> C"
  shows "\<bar>a\<bar> \<le> 2 * \<bar>pev pB b\<bar> / pev pA b"
proof (cases "a = 0")
  case True then show ?thesis using A by simp
next
  case False
  let ?A = "pev pA b"
  let ?B = "pev pB b"
  have "\<bar>a\<bar>^2 * ?A \<le> 2 * a * ?B"
    using L unfolding L_def by (simp add: power2_abs; linarith)
  also have "... \<le> 2 * \<bar>a\<bar> * \<bar>?B\<bar>"
    using abs_ge_self[of "a * ?B"] by (simp add: abs_mult mult.assoc)
  finally have "\<bar>a\<bar> * (\<bar>a\<bar> * ?A) \<le> \<bar>a\<bar> * (2 * \<bar>?B\<bar>)"
    by (simp add: power2_eq_square mult_ac)
  then have "\<bar>a\<bar> * ?A \<le> 2 * \<bar>?B\<bar>" using False by simp
  then show ?thesis using A by (simp add: le_divide_eq)
qed

lemma compact_roof_slab:
  assumes A: "\<And>b. 0 < pev pA b" and ell: "ell \<le> C"
  shows "compact {z. snd z \<in> {l..r} \<and> L (fst z) (snd z) \<le> ell}"
proof (cases "l \<le> r")
  case False then have "{l..r} = {}" by auto
  then show ?thesis by simp
next
  case True
  let ?K = "{z. snd z \<in> {l..r} \<and> L (fst z) (snd z) \<le> ell}"
  have E: "compact {l..r}" "{l..r} \<noteq> {}" using True by simp_all
  have nz: "pev pA y \<noteq> 0" for y using A[of y] by auto
  have cont: "continuous_on {l..r} (\<lambda>b. 2 * \<bar>pev pB b\<bar> / pev pA b)"
    by (intro continuous_intros continuous_at_imp_continuous_on ballI pev_cont) (use nz in auto)
  from continuous_attains_sup[OF E cont] obtain b where b:
    "b \<in> {l..r}" "\<And>y. y \<in> {l..r} \<Longrightarrow> 2 * \<bar>pev pB y\<bar> / pev pA y \<le> 2 * \<bar>pev pB b\<bar> / pev pA b"
    by blast
  let ?M = "2 * \<bar>pev pB b\<bar> / pev pA b"
  let ?R = "{-?M..?M} \<times> {l..r}"
  have "z \<in> ?R" if z: "z \<in> ?K" for z
  proof -
    from z have y: "snd z \<in> {l..r}" and L: "L (fst z) (snd z) \<le> C" using ell by auto
    have "\<bar>fst z\<bar> \<le> ?M"
      by (rule order_trans[OF amplitude_below_roof[OF A L] b(2)[OF y]])
    then show ?thesis using y by (auto simp: abs_le_iff mem_Times_iff)
  qed
  then have eq: "?K = ?R \<inter> {z. L (fst z) (snd z) \<le> ell}" by auto
  have cl: "closed {z. L (fst z) (snd z) \<le> ell}"
    by (rule closed_Collect_le) (use field_continuity(1) in \<open>auto simp: continuous_on_eq_continuous_within\<close>)
  show ?thesis unfolding eq by (intro compact_Int_closed compact_Times compact_Icc cl)
qed

text \<open>
  The left sublevel component has no finite stationary point. At late times
  any visit to a fixed compact slab would force a uniform drop in loss.
\<close>
theorem descent_left_escape:
  assumes A: "\<And>b. 0 < pev pA b" and floor: "\<And>a b. m \<le> L a b"
    and gate: "pev pB gate = 0"
    and no: "\<And>a b. b < gate \<Longrightarrow> gradient_flow_field (a,b) \<noteq> 0"
    and start: "snd z < gate" "L (fst z) (snd z) < C"
  shows "{0..} \<subseteq> gradient.existence_ivl 0 z"
    "filterlim (\<lambda>t. snd (gradient.flow 0 z t)) at_bot at_top"
    "\<And>t. 0 \<le> t \<Longrightarrow> snd (gradient.flow 0 z t) < gate \<and>
      L (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t)) \<le> L (fst z) (snd z)"
proof -
  let ?f = "gradient.flow 0 z"
  let ?L = "\<lambda>p. L (fst p) (snd p)"
  let ?E = "{?L (?f t) | t. 0 \<le> t}"
  let ?ell = "?L z"
  let ?V = "\<lambda>p. (Fa (fst p) (snd p))^2 + (Fb (fst p) (snd p))^2"
  show exists: "{0..} \<subseteq> gradient.existence_ivl 0 z" by (rule gradient_flow_forward_complete[OF floor])
  have orb: "orbit_on {0..} (\<lambda>t. fst (?f t)) (\<lambda>t. snd (?f t))"
    by (rule gradient_flow_orbit[OF exists])
  have dec: "?L (?f t) \<le> ?L (?f s)" if "0 \<le> s" "s \<le> t" for s t
    by (rule flow_loss_decreases[OF _ that(2)]) (use that exists in auto)
  have level: "?L (?f t) \<le> ?ell" if "0 \<le> t" for t using dec[of 0 t] that by simp
  have left: "snd (?f t) < gate" if t: "0 \<le> t" for t
  proof (rule ccontr)
    assume "\<not> snd (?f t) < gate"
    then have tt: "gate \<le> snd (?f t)" by simp
    have cc: "\<And>u. u \<in> {0..t} \<Longrightarrow> isCont (\<lambda>v. snd (?f v)) u"
      using orb by (auto simp: orbit_on_def intro: DERIV_isCont)
    from IVT[of "(\<lambda>v. snd (?f v))" 0 gate t] start(1) tt t cc
    obtain u where u: "0 \<le> u" "snd (?f u) = gate" by auto
    have "C \<le> ?L (?f u)" using A[of gate] gate u(2)
      by (simp add: L_def mult_nonneg_nonneg)
    then show False using level[OF u(1)] start(2) by linarith
  qed
  show "snd (?f t) < gate \<and> ?L (?f t) \<le> ?ell" if "0 \<le> t" for t
    using left[OF that] level[OF that] by simp
  have bdd: "bdd_below ?E" using floor by (auto simp: bdd_below_def)
  have ne: "?E \<noteq> {}" by (rule notI) (auto intro!: exI[of _ 0])
  let ?M = "max 1 (?ell - m)"
  let ?h = "1 / ?M"
  have M: "0 < ?M" by simp
  have h: "0 < ?h" by simp
  have hm: "?h * ?M = 1" using M by simp
  have within: "dist (?f u) (?f t) \<le> 1" if t: "0 \<le> t" "t \<le> u" "u \<le> t+?h" for t u
  proof -
    have seg: "{t..u} \<subseteq> {0..}" using t by auto
    have "(dist (?f u) (?f t))^2 \<le> (u-t) * (?L (?f t)-?L (?f u))"
      using orbit_distance_squared[OF orbit_on_subset[OF orb seg] t(2)] by simp
    also have "... \<le> ?h * ?M"
      by (rule mult_mono) (use t dec[OF t(1,2)] level[OF t(1)] floor[of "fst (?f u)" "snd (?f u)"] in auto)
    finally have "(dist (?f u) (?f t))^2 \<le> (1::real)^2" unfolding hm by simp
    then show ?thesis by (rule power2_le_imp_le) simp
  qed
  show "filterlim (\<lambda>t. snd (?f t)) at_bot at_top"
    unfolding filterlim_at_bot eventually_at_top_linorder
  proof
    fix l :: real
    let ?K = "{p. snd p \<in> {l-1..gate} \<and> ?L p \<le> ?ell}"
    have K: "compact ?K" by (rule compact_roof_slab[OF A less_imp_le[OF start(2)]])
    show "\<exists>T. \<forall>t\<ge>T. snd (?f t) \<le> l"
    proof (cases "?K = {}")
      case True
      show ?thesis
      proof (intro exI[of _ 0] allI impI)
        fix t :: real
        assume t: "0 \<le> t"
        show "snd (?f t) \<le> l"
        proof (rule ccontr)
          assume "\<not> snd (?f t) \<le> l"
          then have "l-1 \<le> snd (?f t)" by linarith
          then have "?f t \<in> ?K" using left[OF t] level[OF t] by auto
          with True show False by (metis empty_iff)
        qed
      qed
    next
      case False
      from continuous_attains_inf[OF K False field_continuity(2)] obtain p where p:
        "p \<in> ?K" "\<And>q. q \<in> ?K \<Longrightarrow> ?V p \<le> ?V q" by blast
      have below: "snd p < gate"
      proof (rule ccontr)
        assume "\<not> snd p < gate"
        then have bp: "snd p = gate" using p(1) by auto
        have "C \<le> ?L p" using A[of gate] gate bp by (simp add: L_def mult_nonneg_nonneg)
        then show False using p(1) start(2) by simp
      qed
      have pos: "0 < ?V p" using no[OF below, of "fst p"]
        by (auto simp: gradient_flow_field_def zero_prod_def intro: add_pos_nonneg add_nonneg_pos)
      have above: "Inf ?E < Inf ?E + ?V p * ?h" using mult_pos_pos[OF pos h] by simp
      then obtain T where T: "0 \<le> T" "?L (?f T) < Inf ?E + ?V p * ?h"
        using cInf_less_iff[OF ne bdd, of "Inf ?E + ?V p * ?h"] by blast
      show ?thesis
      proof (intro exI[of _ T] allI impI, rule ccontr)
        fix t assume t: "T \<le> t" and high: "\<not> snd (?f t) \<le> l"
        have t0: "0 \<le> t" using T t by linarith
        have th: "t \<le> t+?h" using h by simp
        have stay: "?f u \<in> ?K" if u: "u \<in> {t..t+?h}" for u
        proof -
          from u t0 have u0: "0 \<le> u" by auto
          have "dist (?f u) (?f t) \<le> 1" using u by (intro within[OF t0]) auto
          then have "\<bar>snd (?f u) - snd (?f t)\<bar> \<le> 1"
            using dist_snd_le[of "?f u" "?f t"] by (simp add: dist_real_def)
          then have "l-1 \<le> snd (?f u)" using high by linarith
          then show ?thesis using level[OF u0] left[OF u0] by simp
        qed
        have upper: "?L (?f (t+?h)) \<le> ?L (?f t) - ?V p * ?h"
        proof -
          have "-?L (?f t) + ?V p * ((t+?h)-t) \<le> -?L (?f (t+?h))"
          proof (rule tail_derivative_lower_bound[OF th])
            fix u assume u: "u \<in> {t..t+?h}"
            then have u0: "u \<in> {0..}" using t0 by auto
            show "((\<lambda>v. - ?L (?f v)) has_real_derivative ?V (?f u)) (at u)"
              using DERIV_minus[OF dissipation[OF orb u0]] by (simp add: Fa_def Fb_def add.commute)
            show "?V p \<le> ?V (?f u)" by (rule p(2)[OF stay[OF u]])
          qed
          then show ?thesis by simp
        qed
        have "Inf ?E \<le> ?L (?f (t+?h))" by (rule cInf_lower[OF _ bdd]) (use h t0 in auto)
        moreover have "?L (?f (t+?h)) < Inf ?E"
          using upper dec[OF T(1) t] T(2) by linarith
        ultimately show False by simp
      qed
    qed
  qed
qed

text \<open>
  The exit section remains at the tracer's handoff coordinate. Its certified
  enclosure is the section of the strict sublevel component. Shooting from
  backbone points approaching the saddle establishes attachment to that saddle.
\<close>
theorem saddle_crosses_downhill_section:
  assumes A: "\<And>b. 0 < pev pA b" and floor: "\<And>a b. m \<le> L a b"
    and g: "pev pB gate = 0" and exit_left: "b0 < gate"
    and nz: "\<And>b. b < gate \<Longrightarrow> pev pB b \<noteq> 0"
    and none: "\<And>a b. b < gate \<Longrightarrow> gradient_flow_field (a,b) \<noteq> 0"
  shows "\<exists>z. snd z = b0 \<and> L (fst z) (snd z) < C \<and>
    gradient.existence_ivl 0 z = UNIV \<and>
    (gradient.flow 0 z \<longlongrightarrow> (0,gate)) at_bot \<and>
    filterlim (\<lambda>t. snd (gradient.flow 0 z t)) at_bot at_top"
proof -
  let ?q = "(0,gate)"
  let ?K = "{z. snd z \<in> {b0..gate} \<and> L (fst z) (snd z) \<le> C}"
  let ?E = "?K \<inter> {z. snd z = b0}"
  have K: "compact ?K" by (rule compact_roof_slab[OF A order_refl])
  have E: "compact ?E" by (intro compact_Int_closed K closed_Collect_eq continuous_intros)
  have out: "?q \<notin> ?E" using exit_left by auto
  have stat: "gradient_flow_field ?q = 0"
    using g by (simp add: gradient_flow_field_def Fa_def Fb_def zero_prod_def)
  let ?r = "\<lambda>n::nat. 1/(real n + 2)"
  let ?b = "\<lambda>n. gate + (b0-gate) * ?r n"
  let ?z = "\<lambda>n. (a_star (?b n), ?b n)"
  have br: "b0 < ?b n" "?b n < gate" for n
  proof -
    have rr: "0 < ?r n" "?r n < 1" by (simp_all add: divide_less_eq)
    from mult_strict_left_mono_neg[OF rr(2), of "b0-gate"] exit_left
    show "b0 < ?b n" by simp
    from mult_neg_pos[OF _ rr(1), of "b0-gate"] exit_left
    show "?b n < gate" by simp
  qed
  have rlim: "(?r \<longlonglongrightarrow> 0)"
    by (rule real_tendsto_divide_at_top[OF tendsto_const])
      (use filterlim_tendsto_add_at_top[OF tendsto_const[of "2::real"] filterlim_real_sequentially]
        in \<open>simp add: add.commute\<close>)
  have blim: "(?b \<longlonglongrightarrow> gate)"
    using tendsto_add[OF tendsto_const[of gate] tendsto_mult[OF tendsto_const[of "b0-gate"] rlim]] by simp
  have alim: "((\<lambda>n. a_star (?b n)) \<longlonglongrightarrow> 0)"
  proof -
    have "isCont a_star gate"
      unfolding a_star_def by (intro continuous_intros continuous_at_imp_continuous_on DERIV_isCont[OF pev_pder]) (use A[of gate] in auto)
    from isCont_tendsto_compose[OF this blim] g show ?thesis by (simp add: a_star_def)
  qed
  have zlim: "(?z \<longlonglongrightarrow> ?q)" by (rule tendsto_Pair[OF alim blim])
  have sl: "L (fst (?z n)) (snd (?z n)) < C" for n
  proof -
    have "0 < (pev pB (?b n))^2 / pev pA (?b n)"
      using nz[OF br(2)[of n]] A[of "?b n"] by (simp add: divide_pos_pos)
    then show ?thesis using backbone_loss[OF less_imp_neq[OF A[of "?b n"], symmetric], of "a_star (?b n)"] by simp
  qed
  have shots: "\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 (?z n) \<and>
    gradient.flow 0 (?z n) T \<in> ?E \<and>
    (\<forall>u\<in>{0..T}. gradient.flow 0 (?z n) u \<in> ?K)" for n
  proof -
    let ?f = "gradient.flow 0 (?z n)"
    let ?y = "\<lambda>t. snd (?f t)"
    have st: "snd (?z n) < gate" "L (fst (?z n)) (snd (?z n)) < C"
      using br(2)[of n] sl[of n] by simp_all
    have run0: "{0..} \<subseteq> gradient.existence_ivl 0 (?z n)"
      by (rule descent_left_escape(1)[OF A floor g none st(1,2)])
    have lim: "filterlim ?y at_bot at_top"
      by (rule descent_left_escape(2)[OF A floor g none st(1,2)])
    have conf: "snd (?f t) < gate \<and> L (fst (?f t)) (snd (?f t)) \<le> L (fst (?z n)) (snd (?z n))"
        if "0 \<le> t" for t
      by (rule descent_left_escape(3)[where gate=gate, OF A floor g none st(1,2) that])
    have ev: "eventually (\<lambda>t. ?y t \<le> b0) at_top"
      using lim by (simp add: filterlim_at_bot)
    then obtain t0 where t0: "\<And>x. t0 \<le> x \<Longrightarrow> ?y x \<le> b0"
      unfolding eventually_at_top_linorder by blast
    let ?t = "max t0 0"
    have t: "0 \<le> ?t" "?y ?t \<le> b0" using t0[of ?t] by simp_all
    have cont: "isCont (\<lambda>u. -?y u) v" if "0 \<le> v" "v \<le> ?t" for v
    proof -
      have "v \<in> {0..}" using that by simp
      then have "isCont ?y v" using orbit_continuous[OF gradient_flow_orbit[OF run0], of v] by blast
      then show ?thesis by (rule isCont_minus)
    qed
    have y0: "-?y 0 \<le> -b0" using br(1)[of n] by simp
    have yt: "-b0 \<le> -?y ?t" using t(2) by simp
    from first_hit[OF cont t(1) y0 yt]
    obtain T where T: "0 \<le> T" "T \<le> ?t" "?y T = b0" "\<And>u. u \<in> {0..T} \<Longrightarrow> b0 \<le> ?y u"
      by auto
    have exist: "T \<in> gradient.existence_ivl 0 (?z n)" using run0 T(1) by auto
    have stay: "?f u \<in> ?K" if "u \<in> {0..T}" for u
      using T(4)[OF that] conf[of u] that sl[of n] by auto
    have "T \<in> {0..T}" using T(1) by simp
    then have "?f T \<in> ?E" using stay T(3) by blast
    with T(1) stay exist show ?thesis by (intro exI[of _ T]) blast
  qed
  define delay where "delay n = (SOME T. 0 \<le> T \<and> T \<in> gradient.existence_ivl 0 (?z n) \<and>
    gradient.flow 0 (?z n) T \<in> ?E \<and> (\<forall>u\<in>{0..T}. gradient.flow 0 (?z n) u \<in> ?K))" for n
  have delays: "0 \<le> delay n \<and> delay n \<in> gradient.existence_ivl 0 (?z n) \<and>
    gradient.flow 0 (?z n) (delay n) \<in> ?E \<and> (\<forall>u\<in>{0..delay n}. gradient.flow 0 (?z n) u \<in> ?K)" for n
    unfolding delay_def by (rule someI_ex[OF shots])
  note ds = delays[THEN conjunct1] delays[THEN conjunct2, THEN conjunct1]
    delays[THEN conjunct2, THEN conjunct2, THEN conjunct1]
    delays[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN bspec]
  from gradient_past_shooting[OF K E out zlim stat ds] obtain p where p:
    "p \<in> ?E" "{..0} \<subseteq> gradient.existence_ivl 0 p"
    "\<And>t. t \<le> 0 \<Longrightarrow> gradient.flow 0 p t \<in> ?K" by blast
  let ?f = "gradient.flow 0 p"
  have b: "snd p = b0" using p(1) by simp
  have b': "snd p < gate" using b exit_left by simp
  have past: "orbit_on {..0} (\<lambda>t. fst (?f t)) (\<lambda>t. snd (?f t))"
    by (rule gradient_flow_orbit[OF p(2)])
  have uniq: "v = ?q" if v: "v \<in> ?K" and f: "Fa (fst v) (snd v) = 0" "Fb (fst v) (snd v) = 0" for v
  proof -
    have zero: "gradient_flow_field v = 0" using f by (simp add: gradient_flow_field_def zero_prod_def)
    have eq: "snd v = gate" using v zero none[of "snd v" "fst v"] by (cases v) (auto simp: less_le)
    have "fst v = 0" using f(1) eq g A[of gate] by (simp add: Fa_def)
    then show ?thesis using eq by (simp add: prod_eq_iff)
  qed
  have pp: "(fst (?f t),snd (?f t)) \<in> ?K" if "t \<le> 0" for t
    using p(3)[OF that] by simp
  have lim: "((\<lambda>t. (fst (?f t),snd (?f t))) \<longlongrightarrow> ?q) at_bot"
    by (rule compact_backward_limit[where K="?K", OF past K pp uniq])
  have limit: "(?f \<longlongrightarrow> ?q) at_bot" using lim by simp
  have moving: "gradient_flow_field (?f t) \<noteq> 0" if t: "t \<le> 0" for t
  proof
    assume zero: "gradient_flow_field (?f t) = 0"
    have tm: "t \<in> gradient.existence_ivl 0 p" using p(2) t by auto
    have t0: "t + (-t) \<in> gradient.existence_ivl 0 p" using p(2) by auto
    have "?f t = p" using gradient_flow_rebase[OF tm t0] gradient_flow_stationary[OF zero, of 0 "-t"] by simp
    with zero none[OF b',of "fst p"] show False by (cases p) simp
  qed
  have strict: "L (fst p) (snd p) < C"
  proof -
    have decrease: "L (fst (?f 0)) (snd (?f 0)) < L (fst (?f (-1))) (snd (?f (-1)))"
    proof (rule DERIV_neg_imp_decreasing[of "-1" 0])
      fix t :: real
      assume t: "-1 \<le> t" "t \<le> 0"
      let ?d = "- ((Fa (fst (?f t)) (snd (?f t)))^2 + (Fb (fst (?f t)) (snd (?f t)))^2)"
      have der: "((\<lambda>u. L (fst (?f u)) (snd (?f u))) has_real_derivative ?d) (at t)"
        using dissipation[OF past, of t] t by (simp add: Fa_def Fb_def)
      have "0 < (Fa (fst (?f t)) (snd (?f t)))^2 + (Fb (fst (?f t)) (snd (?f t)))^2"
        using moving[OF t(2)] by (auto simp: gradient_flow_field_def zero_prod_def intro: add_pos_nonneg add_nonneg_pos)
      then have "?d < 0" by simp
      with der show "\<exists>d. ((\<lambda>u. L (fst (?f u)) (snd (?f u))) has_real_derivative d) (at t) \<and> d < 0" by blast
    qed simp
    then show ?thesis using p(3)[of "-1"] by simp
  qed
  have complete: "gradient.existence_ivl 0 p = UNIV"
  proof (rule equalityI)
    show "gradient.existence_ivl 0 p \<subseteq> UNIV" by simp
    have forward: "{0..} \<subseteq> gradient.existence_ivl 0 p"
      by (rule gradient_flow_forward_complete[OF floor])
    show "UNIV \<subseteq> gradient.existence_ivl 0 p"
    proof
      fix u :: real
      assume "u \<in> UNIV"
      show "u \<in> gradient.existence_ivl 0 p"
      proof (cases "0 \<le> u")
        case True
        then show ?thesis using forward by auto
      next
        case False
        then show ?thesis using p(2) by auto
      qed
    qed
  qed
  have escape: "filterlim (\<lambda>t. snd (?f t)) at_bot at_top"
    by (rule descent_left_escape(2)[where gate=gate, OF A floor g none b' strict])
  show ?thesis using b strict complete limit escape by (intro exI[of _ p]) simp
qed

end

definition globally_positive where
  "globally_positive p r = (0 < r \<and> ray_pos p (-r) (-1) \<and> pos_on 10 p (-r) r \<and> ray_pos p r 1)"

lemma globally_positive_sound:
  assumes ok: "globally_positive p r"
  shows "0 < pev p b"
proof -
  from ok have s: "0 < r" "ray_pos p (-r) (-1)" "pos_on 10 p (-r) r" "ray_pos p r 1"
    by (simp_all add: globally_positive_def)
  show ?thesis
  proof (cases "b < -r")
    case True
    then have "0 \<le> -r-b" by simp
    from ray_pos_sound[OF s(2) this] show ?thesis by simp
  next
    case False
    note left = False
    show ?thesis
    proof (cases "r < b")
      case True
      then have "0 \<le> b-r" by simp
      from ray_pos_sound[OF s(4) this] show ?thesis by simp
    next
      case False
      with left show ?thesis by (intro pos_on_sound[OF s(3)]) auto
    qed
  qed
qed

abbreviation "escape_N A B \<equiv> psub (pmul (pder A) B) (smul 2 (pmul (pder B) A))"

definition downhill_section_ok where
  "downhill_section_ok A B C r bl bu b0 \<longleftrightarrow>
    b0 < bl \<and> bl < bu \<and> root_ok 6 B bl bu False \<and>
    ray_pos B bl (-1) \<and> ray_pos (escape_N A B) bl (-1) \<and> pos_on 6 (escape_N A B) bl bu \<and>
    globally_positive A r \<and> globally_positive (psub (smul (C+1) A) (pmul B B)) r \<and>
    tail_degree B < tail_degree A"

text \<open>
  A fixed left section of the below-roof component cuts the unstable branch
  of the outer saddle. Every point of that open section escapes to the same
  end. The exact section coordinate can come from the numerical tracer.
\<close>
theorem checked_downhill_section:
  assumes ok: "downhill_section_ok A B C r bl bu b0"
  shows "\<exists>gate z. bl < gate \<and> gate < bu \<and> pev B gate = 0 \<and>
    model.hessian_det A B 0 gate < 0 \<and> fst z > 0 \<and> fst z < 2 * pev B b0 / pev A b0 \<and> snd z = b0 \<and>
    ll_on_open.existence_ivl UNIV (\<lambda>_. model.gradient_flow_field A B) UNIV 0 z = UNIV \<and>
    (ll_on_open.flow UNIV (\<lambda>_. model.gradient_flow_field A B) UNIV 0 z \<longlongrightarrow> (0,gate)) at_bot \<and>
    (\<forall>a. 0 < a \<and> a < 2 * pev B b0 / pev A b0 \<longrightarrow>
      ((\<lambda>t. fst (ll_on_open.flow UNIV (\<lambda>_. model.gradient_flow_field A B) UNIV 0 (a,b0) t))
        \<longlongrightarrow> 0) at_top \<and>
      filterlim (\<lambda>t. snd (ll_on_open.flow UNIV (\<lambda>_. model.gradient_flow_field A B) UNIV 0 (a,b0) t))
        at_bot at_top)"
proof -
  interpret F: model A B C by unfold_locales
  from ok have w: "b0 < bl" "bl < bu" "root_ok 6 B bl bu False"
    "ray_pos B bl (-1)" "ray_pos (escape_N A B) bl (-1)" "pos_on 6 (escape_N A B) bl bu"
    "globally_positive A r" "globally_positive (psub (smul (C+1) A) (pmul B B)) r"
    "tail_degree B < tail_degree A"
    by (simp_all add: downhill_section_ok_def)
  from root_ok_sound[OF w(3,2)] obtain gate where g:
    "bl < gate" "gate < bu" "pev B gate = 0"
    "\<And>b. bl < b \<Longrightarrow> b < bu \<Longrightarrow> pev B b = 0 \<Longrightarrow> b = gate"
    by blast
  have in_gate: "gate \<in> {bl..bu}" using g(1,2) by auto
  have deriv: "pev (pder B) gate < 0"
    using bspec[OF root_ok_sound[OF w(3,2), THEN conjunct2] in_gate] by simp
  have saddle: "F.hessian_det 0 gate < 0" using deriv
    by (simp add: F.hessian_det_def zero_less_power2)
  have b0: "b0 < gate" using w(1) g(1) by linarith
  have A: "0 < pev A b" for b by (rule globally_positive_sound[OF w(7)])
  have floor: "-1 \<le> F.L a b" for a b
  proof -
    have "0 < pev (psub (smul (C+1) A) (pmul B B)) b"
      by (rule globally_positive_sound[OF w(8)])
    then have "0 \<le> pev (psub (smul (C - (-1)) A) (pmul B B)) b" by simp
    then show ?thesis by (rule F.loss_bound_from_backbone[OF A])
  qed
  have Bleft: "0 < pev B b" if "b \<le> bl" for b
    using ray_pos_sound[OF w(4), of "bl-b"] that by simp
  have nz: "pev B b \<noteq> 0" if "b < gate" for b
  proof (cases "b \<le> bl")
    case True
    from Bleft[OF True] show ?thesis by simp
  next
    case False
    then show ?thesis using g(4)[of b] that g(2) by auto
  qed
  have posN: "0 < pev (escape_N A B) b" if "b < gate" for b
  proof (cases "b \<le> bl")
    case True
    then show ?thesis using ray_pos_sound[OF w(5), of "bl-b"] by simp
  next
    case False
    then show ?thesis by (intro pos_on_sound[OF w(6)]) (use that g(2) in auto)
  qed
  have no: "F.gradient_flow_field (a,b) \<noteq> 0" if "b < gate" for a b
  proof -
    have "pev (bn_p A B) b \<noteq> 0" using nz[OF that] posN[OF that] by (simp add: bn_p_def)
    then show ?thesis using F.critical_iff[OF less_imp_neq[OF A, symmetric], of a b]
      by (simp add: F.gradient_flow_field_def zero_prod_def)
  qed
  have section_loss: "F.L a b0 < C \<longleftrightarrow> 0 < a \<and> a < 2 * pev B b0 / pev A b0" for a
  proof -
    have B0: "0 < pev B b0" by (rule Bleft) (use w(1) in simp)
    have "F.L a b0 < C \<longleftrightarrow> a * (a * pev A b0 - 2 * pev B b0) < 0"
      by (simp add: F.L_def power2_eq_square algebra_simps)
    also have "... \<longleftrightarrow> 0 < a \<and> a < 2 * pev B b0 / pev A b0"
    proof (cases "0 < a")
      case True then show ?thesis using A[of b0] by (simp add: mult_less_0_iff less_divide_eq)
    next
      case False
      have "a * pev A b0 \<le> 0" using False A[of b0] by (simp add: mult_nonpos_nonneg)
      with False B0 show ?thesis by (auto simp: mult_less_0_iff)
    qed
    finally show ?thesis .
  qed
  from F.saddle_crosses_downhill_section[OF A floor g(3) b0 nz no] obtain z where z:
    "snd z = b0" "F.L (fst z) (snd z) < C" "F.gradient.existence_ivl 0 z = UNIV"
    "(F.gradient.flow 0 z \<longlongrightarrow> (0,gate)) at_bot" by blast
  have endpoints: "((\<lambda>t. fst (F.gradient.flow 0 (a,b0) t)) \<longlongrightarrow> 0) at_top"
    "filterlim (\<lambda>t. snd (F.gradient.flow 0 (a,b0) t)) at_bot at_top"
    if a: "0 < a \<and> a < 2 * pev B b0 / pev A b0" for a
  proof -
    have start: "F.L a b0 < C" using a section_loss by blast
    let ?f = "F.gradient.flow 0 (a,b0)"
    have at_end: "filterlim (\<lambda>t. snd (?f t)) at_bot at_top"
      using F.descent_left_escape(2)[OF A floor g(3) no, of "(a,b0)"] start b0 by simp
    show "filterlim (\<lambda>t. snd (?f t)) at_bot at_top" by (rule at_end)
    have ratio: "((\<lambda>t. pev B (snd (?f t)) / pev A (snd (?f t))) \<longlongrightarrow> 0) at_top"
      unfolding pev_is_poly
      by (rule filterlim_compose[OF poly_divide_tendsto_0_at_infinity
        filterlim_at_bot_imp_at_infinity[OF at_end]]) (use w(9) tail_degree_sound in auto)
    have bound: "((\<lambda>t. 2 * \<bar>pev B (snd (?f t)) / pev A (snd (?f t))\<bar>) \<longlongrightarrow> 0) at_top"
      using tendsto_mult[OF tendsto_const[of "2::real"] tendsto_rabs[OF ratio]] by simp
    have le: "eventually (\<lambda>t. \<bar>fst (?f t)\<bar> \<le> 2 * \<bar>pev B (snd (?f t)) / pev A (snd (?f t))\<bar>) at_top"
    proof (rule eventually_mono[OF eventually_ge_at_top[of "0::real"]])
      fix t :: real
        assume t: "0 \<le> t"
      have L: "F.L (fst (?f t)) (snd (?f t)) \<le> C"
        using F.descent_left_escape(3)[OF A floor g(3) no, of "(a,b0)" t] t start b0
        by auto
      show "\<bar>fst (?f t)\<bar> \<le> 2 * \<bar>pev B (snd (?f t)) / pev A (snd (?f t))\<bar>"
        using F.amplitude_below_roof[OF A L] A[of "snd (?f t)"] by (simp add: abs_divide)
    qed
    show "((\<lambda>t. fst (?f t)) \<longlongrightarrow> 0) at_top"
      by (rule Lim_null_comparison[OF _ bound]) (use le in simp)
  qed
  have z_interval: "0 < fst z" "fst z < 2 * pev B b0 / pev A b0"
    using z(2) z(1) section_loss[of "fst z"] by auto
  have all_ends: "\<forall>a. 0 < a \<and> a < 2 * pev B b0 / pev A b0 \<longrightarrow>
      ((\<lambda>t. fst (F.gradient.flow 0 (a,b0) t)) \<longlongrightarrow> 0) at_top \<and>
      filterlim (\<lambda>t. snd (F.gradient.flow 0 (a,b0) t)) at_bot at_top"
  proof (intro allI impI)
    fix a assume a: "0 < a \<and> a < 2 * pev B b0 / pev A b0"
    show "((\<lambda>t. fst (F.gradient.flow 0 (a,b0) t)) \<longlongrightarrow> 0) at_top \<and>
      filterlim (\<lambda>t. snd (F.gradient.flow 0 (a,b0) t)) at_bot at_top"
      using endpoints[OF a] by blast
  qed
  show ?thesis
    by (intro exI[of _ gate] exI[of _ z] conjI g(1-3) saddle z_interval z(1,3,4) all_ends)
qed

end
