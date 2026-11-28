theory Stable_Transport
  imports Stable_Continuation Spong_ODE.Saddle_Shooting
begin

abbreviation strip_state where
  "strip_state a w lo up z \<equiv> \<exists>s\<in>{0..1}.
    fst z = a + w * s \<and> pev lo s \<le> snd z \<and> snd z \<le> pev up s"

context model
begin

theorem positive_strip_exit:
  assumes w: "0 < w" and c: "0 < c"
    and domain: "compact K"
    and box: "\<And>z. strip_state a w lo up z \<Longrightarrow> z \<in> K"
    and rate: "\<And>x y. strip_state a w lo up (x,y) \<Longrightarrow> c \<le> Fa x y"
    and low: "\<And>s. s \<in> {0..1} \<Longrightarrow>
      0 < w * Fb (a + w * s) (pev lo s) - pev (pder lo) s * Fa (a + w * s) (pev lo s)"
    and high: "\<And>s. s \<in> {0..1} \<Longrightarrow>
      w * Fb (a + w * s) (pev up s) - pev (pder up) s * Fa (a + w * s) (pev up s) < 0"
    and entry: "fst z = a" "pev lo 0 \<le> snd z" "snd z \<le> pev up 0"
  shows "\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 z \<and>
     fst (gradient.flow 0 z T) = a + w \<and>
     (\<forall>t\<in>{0..T}. strip_state a w lo up (gradient.flow 0 z t))"
proof -
  let ?E = "gradient.existence_ivl 0 z"
  let ?f = "gradient.flow 0 z"
  let ?x = "\<lambda>t. fst (?f t)"
  let ?y = "\<lambda>t. snd (?f t)"
  let ?T = "w/c + 1"
  have Tpos: "0 \<le> ?T" using divide_pos_pos[OF w c] by linarith
  have initial: "?f 0 = z" by simp
  have seg: "{0..t} \<subseteq> ?E" if "0 \<le> t" "t \<in> ?E" for t
    using gradient.closed_segment_subset_existence_ivl[OF that(2)] that
    by (simp add: closed_segment_eq_real_ivl)
  have dx: "(?x has_real_derivative Fa (?x s) (?y s)) (at s)"
    and dy: "(?y has_real_derivative Fb (?x s) (?y s)) (at s)" if "s \<in> ?E" for s
    using gradient_flow_orbit[of "{s}" 0 z] that by (simp_all add: orbit_on_def Fa_def Fb_def)
  have stay: "strip_state a w lo up (?f t)"
    if t: "0 \<le> t" "t \<in> ?E" and before: "\<And>s. s \<in> {0..t} \<Longrightarrow> ?x s \<le> a + w" for t
  proof -
    have g: "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and>
       ?x t = a + w * s \<and> pev lo s \<le> ?y t \<and> ?y t \<le> pev up s"
    proof (rule funnel[where cx="?x" and cy="?y" and sg=1 and ?t0.0=0 and T=t
          and ?s0.0=0 and fx="\<lambda>s. Fa (?x s) (?y s)" and fy="\<lambda>s. Fb (?x s) (?y s)"])
      show "(?x has_real_derivative Fa (?x s) (?y s)) (at s)"
        "(?y has_real_derivative Fb (?x s) (?y s)) (at s)" if "0 \<le> s" "s \<le> t" for s
        using seg[OF t] dx dy that by auto
      show "0 < 1 * w" "0 \<le> (0::real)" "(0::real) \<le> 1" using w by simp_all
      show "?x 0 = a + w * 0" "pev lo 0 \<le> ?y 0" "?y 0 \<le> pev up 0" using entry by simp_all
      show "1 * ?x s \<le> 1 * (a + w)" if "0 \<le> s" "s \<le> t" for s
        using before that by simp
      show "1 * (w * Fb (?x v) (?y v) - pev (pder up) s * Fa (?x v) (?y v)) < 0"
        if "0 \<le> s" "s \<le> 1" "?x v = a + w * s" "?y v = pev up s" for s v
        using high[of s] that by simp
      show "0 < 1 * (w * Fb (?x v) (?y v) - pev (pder lo) s * Fa (?x v) (?y v))"
        if "0 \<le> s" "s \<le> 1" "?x v = a + w * s" "?y v = pev lo s" for s v
        using low[of s] that by simp
      show "0 < 1 * Fa (?x v) (?y v)"
        if "?x v = a" "pev lo 0 \<le> ?y v" "?y v \<le> pev up 0" for v
      proof -
        have "strip_state a w lo up (?x v,?y v)"
          by (rule bexI[of _ 0]) (use that in auto)
        from rate[OF this] c show ?thesis by simp
      qed
      show "0 \<le> t" "t \<le> t" using t by simp_all
    qed
    from g show ?thesis by fastforce
  qed
  have hit: "\<exists>t. t \<in> {0..?T} \<and> t \<in> ?E \<and> ?x t \<ge> a + w"
  proof (rule ccontr)
    assume no: "\<not> ?thesis"
    have state: "strip_state a w lo up (?f t)" if t: "t \<in> {0..?T}" "t \<in> ?E" for t
    proof (rule stay)
      show "0 \<le> t" "t \<in> ?E" using t by simp_all
      fix s assume "s \<in> {0..t}"
      then have "s \<in> {0..?T}" "s \<in> ?E" using t seg[of t] by auto
      with no show "?x s \<le> a + w" by fastforce
    qed
    have full: "{0..?T} \<subseteq> ?E"
    proof (rule gradient.subset_mem_compact_implies_subset_existence_interval[where K=K])
      fix t assume "t \<in> {0..?T}" "t \<in> ?E"
      then show "?f t \<in> K" by (intro box state)
    qed (use Tpos domain in \<open>auto intro: is_interval_cc\<close>)
    have v: "?x 0 + c * (?T - 0) \<le> ?x ?T"
    proof (rule tail_derivative_lower_bound[OF Tpos, where D="\<lambda>s. Fa (?x s) (?y s)"])
      fix t assume t: "t \<in> {0..?T}"
      have E: "t \<in> ?E" using t full by blast
      show "(?x has_real_derivative Fa (?x t) (?y t)) (at t)" by (rule dx[OF E])
      show "c \<le> Fa (?x t) (?y t)" using rate[of "?x t" "?y t"] state[OF t E] by simp
    qed
    have last: "?x ?T \<ge> a + w" using v c entry by (simp add: algebra_simps)
    have T': "?T \<in> {0..?T}" using Tpos by simp
    have "?T \<in> ?E" by (rule subsetD[OF full T'])
    with last T' no show False by blast
  qed
  then obtain t where t: "t \<in> {0..?T}" "t \<in> ?E" "a + w \<le> ?x t" by blast
  have t0: "0 \<le> t" using t(1) by simp
  have cont: "isCont ?x u" if "0 \<le> u" "u \<le> t" for u
    by (rule DERIV_isCont[OF dx]) (use seg[OF t0 t(2)] that in auto)
  have x0: "?x 0 \<le> a + w" using w entry by simp
  from first_hit[OF cont t0 x0 t(3)] obtain s where s: "0 \<le> s" "s \<le> t" "?x s = a + w"
      "\<And>v. 0 \<le> v \<Longrightarrow> v \<le> s \<Longrightarrow> ?x v \<le> a + w" by blast
  have E: "s \<in> ?E" using s seg[OF t0 t(2)] by auto
  have "strip_state a w lo up (?f v)" if "v \<in> {0..s}" for v
    by (rule stay) (use seg[OF s(1) E] s that in auto)
  with s E show ?thesis by blast
qed

theorem positive_cone_launch:
  assumes stat: "gradient_flow_field (a,b) = 0"
    and e: "a < e" and slopes: "lo < hi" and m: "0 < m"
    and rate: "\<And>r v. 0 < r \<Longrightarrow> r \<le> e - a \<Longrightarrow> lo \<le> v \<Longrightarrow> v \<le> hi
      \<Longrightarrow> m * r \<le> Fa (a + r) (b + r * v)"
    and low: "\<And>r. 0 < r \<Longrightarrow> r \<le> e - a \<Longrightarrow>
      0 < Fb (a + r) (b + r * lo) - lo * Fa (a + r) (b + r * lo)"
    and high: "\<And>r. 0 < r \<Longrightarrow> r \<le> e - a \<Longrightarrow>
      Fb (a + r) (b + r * hi) - hi * Fa (a + r) (b + r * hi) < 0"
  shows "\<exists>p. fst p = e \<and> b + (e - a) * lo \<le> snd p \<and> snd p \<le> b + (e - a) * hi \<and>
      {..0} \<subseteq> gradient.existence_ivl 0 p \<and> (gradient.flow 0 p \<longlongrightarrow> (a,b)) at_bot \<and>
      (\<forall>t\<le>0. a < fst (gradient.flow 0 p t))"
proof -
  let ?W = "e - a"
  let ?bound = "(e - a) * max (abs lo) (abs hi)"
  let ?K = "{z. a \<le> fst z \<and> fst z \<le> e \<and>
      b + (fst z - a) * lo \<le> snd z \<and> snd z \<le> b + (fst z - a) * hi}"
  let ?J = "{e} \<times> {b + ?W * lo..b + ?W * hi}"
  have W: "0 < ?W" using e by simp
  have J: "compact ?J" by (intro compact_Times compact_Icc) simp
  have q: "(a,b) \<notin> ?J" using e by auto
  have closedK: "closed ?K" by (intro closed_Collect_conj closed_Collect_le continuous_intros)
  have bounded: "z \<in> {a..e} \<times> {b - ?bound..b + ?bound}" if z: "z \<in> ?K" for z
  proof -
    let ?r = "fst z - a"
    let ?B0 = "max (abs lo) (abs hi)"
    have r: "0 \<le> ?r" "?r \<le> ?W" using z by auto
    have B0: "0 \<le> ?B0" by simp
    have candidates: "- ?B0 \<le> lo" "hi \<le> ?B0" by (simp_all add: abs_le_iff)
    have left: "?r * (- ?B0) \<le> ?r * lo" by (rule mult_left_mono[OF candidates(1) r(1)])
    have right: "?r * hi \<le> ?r * ?B0" by (rule mult_left_mono[OF candidates(2) r(1)])
    have bound: "?r * ?B0 \<le> ?W * ?B0" by (rule mult_right_mono[OF r(2) B0])
    have zz: "b + ?r * lo \<le> snd z" "snd z \<le> b + ?r * hi" using z by auto
    have left': "- (?r * ?B0) \<le> ?r * lo" using left by simp
    have "b - ?bound \<le> snd z" "snd z \<le> b + ?bound" using zz left' right bound by linarith+
    then show ?thesis using z by (simp add: mem_Times_iff)
  qed
  have K: "compact ?K"
  proof -
    have "?K = ({a..e} \<times> {b - ?bound..b + ?bound}) \<inter> ?K" using bounded by blast
    moreover have "compact (({a..e} \<times> {b - ?bound..b + ?bound}) \<inter> ?K)"
      by (intro compact_Int_closed compact_Times compact_Icc closedK)
    ultimately show ?thesis by simp
  qed
  let ?r = "\<lambda>n::nat. ?W / (real n + 2)"
  let ?seed = "\<lambda>n. (a + ?r n,b + ?r n * lo)"
  have r: "0 < ?r n" "?r n < ?W" for n using W by (simp_all add: divide_less_eq)
  have rlim: "(?r \<longlonglongrightarrow> 0)"
    by (rule real_tendsto_divide_at_top[OF tendsto_const])
            (use filterlim_tendsto_add_at_top[OF tendsto_const[of "2::real"] filterlim_real_sequentially]
        in \<open>simp add: add.commute\<close>)
  have sx: "((\<lambda>n. a + ?r n) \<longlonglongrightarrow> a)"
    using tendsto_add[OF tendsto_const[of a] rlim] by simp
  have sy: "((\<lambda>n. b + ?r n * lo) \<longlonglongrightarrow> b)"
    using tendsto_add[OF tendsto_const[of b] tendsto_mult[OF rlim tendsto_const[of lo]]] by simp
  have seeds: "(?seed \<longlonglongrightarrow> (a,b))" by (rule tendsto_Pair[OF sx sy])
  have exits: "\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 (?seed n) \<and>
      gradient.flow 0 (?seed n) T \<in> ?J \<and>
      (\<forall>s\<in>{0..T}. gradient.flow 0 (?seed n) s \<in> ?K)" for n
  proof -
    let ?d = "?W - ?r n"
    let ?xl = "a + ?r n"
    let ?l = "[b + ?r n * lo, ?d * lo]"
    let ?u = "[b + ?r n * hi, ?d * hi]"
    have d: "0 < ?d" using r(2)[of n] by simp
    have param: "strip_state ?xl ?d ?l ?u z \<Longrightarrow> z \<in> ?K" for z
    proof -
      assume "strip_state ?xl ?d ?l ?u z"
      then obtain s where s: "0 \<le> s" "s \<le> 1" "fst z = ?xl + ?d * s"
        "pev ?l s \<le> snd z" "snd z \<le> pev ?u s" by auto
      have "?d * s \<le> ?d" using mult_left_mono[OF s(2) less_imp_le[OF d]] by simp
      moreover have "0 \<le> ?d * s" by (intro mult_nonneg_nonneg) (use d s in auto)
      ultimately have travel: "0 \<le> ?d * s" "?d * s \<le> ?d" by simp_all
      have lo': "pev ?l s = b + (?r n + ?d * s) * lo" by (simp add: algebra_simps)
      have hi': "pev ?u s = b + (?r n + ?d * s) * hi" by (simp add: algebra_simps)
      have delta: "fst z - a = ?r n + ?d * s" using s(3) by (simp add: add.assoc)
      have a: "a \<le> fst z" using delta r(1)[of n] travel(1) by linarith
      have e: "fst z \<le> e" using delta travel(2) by linarith
      show ?thesis using a e s(4,5) unfolding lo' hi'
        by (simp only: mem_Collect_eq delta; blast)
    qed
    have travel: "m * ?r n \<le> Fa x y" if st: "strip_state ?xl ?d ?l ?u (x,y)" for x y
    proof -
      from st obtain s where s: "0 \<le> s" "x = ?xl + ?d * s" by auto
      have ds: "0 \<le> ?d * s" using d s(1) by simp
      have r0: "?r n \<le> x - a" using s(2) ds by linarith
      have rpos: "0 < x - a" using r(1)[of n] r0 by linarith
      have K': "(x,y) \<in> ?K" by (rule param[OF st])
      let ?v = "(y - b)/(x - a)"
      have v: "lo \<le> ?v" "?v \<le> hi" using K' rpos by (simp_all add: le_divide_eq divide_le_eq mult.commute)
      have x: "a + (x - a) = x" and y: "b + (x - a) * ?v = y" using rpos by simp_all
      have "m * ?r n \<le> m * (x - a)" by (rule mult_left_mono[OF r0 less_imp_le[OF m]])
      also have "... \<le> Fa x y" using rate[OF rpos _ v] K' unfolding x y by simp
      finally show ?thesis .
    qed
    have walls: "0 < ?d * Fb (?xl + ?d * s) (pev ?l s) - pev (pder ?l) s * Fa (?xl + ?d * s) (pev ?l s)"
      "?d * Fb (?xl + ?d * s) (pev ?u s) - pev (pder ?u) s * Fa (?xl + ?d * s) (pev ?u s) < 0"
      if s: "s \<in> {0..1}" for s
    proof -
      let ?z = "?r n + ?d * s"
      have s0: "0 \<le> s" and s1: "s \<le> 1" using s by auto
      have ds0: "0 \<le> ?d * s" using d s0 by simp
      have ds1: "?d * s \<le> ?d" using mult_left_mono[OF s1 less_imp_le[OF d]] by simp
      have z: "0 < ?z" "?z \<le> ?W" using ds0 ds1 r(1)[of n] by linarith+
      have lv: "pev ?l s = b + ?z * lo" and uv: "pev ?u s = b + ?z * hi" by (simp_all add: algebra_simps)
      have x: "?xl + ?d * s = a + ?z" by (simp add: add.assoc)
      show "0 < ?d * Fb (?xl + ?d * s) (pev ?l s) - pev (pder ?l) s * Fa (?xl + ?d * s) (pev ?l s)"
        using mult_pos_pos[OF d low[OF z]] by (simp add: lv x algebra_simps)
      have neg: "?d * (Fb (a + ?z) (b + ?z * hi) - hi * Fa (a + ?z) (b + ?z * hi)) < 0"
        by (rule mult_pos_neg[OF d high[OF z]])
      then show "?d * Fb (?xl + ?d * s) (pev ?u s) - pev (pder ?u) s * Fa (?xl + ?d * s) (pev ?u s) < 0"
        by (simp add: uv x algebra_simps)
    qed
    have ord: "pev ?l 0 \<le> snd (?seed n)" "snd (?seed n) \<le> pev ?u 0"
      using mult_left_mono[OF less_imp_le[OF slopes] less_imp_le[OF r(1)]] by simp_all
    have init: "fst (?seed n) = ?xl" by simp
    have c: "0 < m * ?r n" by (rule mult_pos_pos[OF m r(1)])
    obtain T where
      T: "0 \<le> T" "T \<in> gradient.existence_ivl 0 (?seed n)" "fst (gradient.flow 0 (?seed n) T) = ?xl + ?d"
      "\<forall>t\<in>{0..T}. strip_state ?xl ?d ?l ?u (gradient.flow 0 (?seed n) t)"
      using positive_strip_exit[OF d c K param travel walls(1) walls(2) init ord] by blast
    have inK: "gradient.flow 0 (?seed n) t \<in> ?K" if "t \<in> {0..T}" for t
      using param T(4) that by blast
    have J': "gradient.flow 0 (?seed n) T \<in> ?J" using inK[of T] T by (simp add: mem_Times_iff)
    show ?thesis
      by (rule exI[of _ T], intro conjI T(1,2) J' ballI inK)
  qed
  define delay where "delay n = (SOME T. 0 \<le> T \<and> T \<in> gradient.existence_ivl 0 (?seed n) \<and>
    gradient.flow 0 (?seed n) T \<in> ?J \<and>
    (\<forall>s\<in>{0..T}. gradient.flow 0 (?seed n) s \<in> ?K))" for n
  have delays: "0 \<le> delay n \<and> delay n \<in> gradient.existence_ivl 0 (?seed n) \<and>
    gradient.flow 0 (?seed n) (delay n) \<in> ?J \<and>
    (\<forall>s\<in>{0..delay n}. gradient.flow 0 (?seed n) s \<in> ?K)" for n
    unfolding delay_def by (rule someI_ex[OF exits])
  note delay_facts = delays[THEN conjunct1] delays[THEN conjunct2, THEN conjunct1]
    delays[THEN conjunct2, THEN conjunct2, THEN conjunct1]
    delays[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN bspec]
  obtain p where p: "p \<in> ?J" "{..0} \<subseteq> gradient.existence_ivl 0 p"
      "\<And>t. t \<le> 0 \<Longrightarrow> gradient.flow 0 p t \<in> ?K"
  proof -
    from gradient_past_shooting[OF K J q seeds stat delay_facts] obtain p where
      "p \<in> ?J" "{..0} \<subseteq> gradient.existence_ivl 0 p"
      "\<forall>t\<le>0. gradient.flow 0 p t \<in> ?K" by blast
    then show thesis by (intro that) auto
  qed
  let ?f = "gradient.flow 0 p"
  let ?x = "\<lambda>t. fst (?f t)"
  let ?y = "\<lambda>t. snd (?f t)"
  have pe: "fst p = e" using p(1) by (simp add: mem_Times_iff)
  have D: "t \<in> gradient.existence_ivl 0 p" if "t \<le> 0" for t using p(2) that by auto
  have above: "a < ?x t" if t: "t \<le> 0" for t
  proof (rule ccontr)
    assume "\<not> a < ?x t"
    then have eq: "?x t = a" using p(3)[OF t] by auto
    have q': "?f t = (a,b)" using p(3)[OF t] by (simp add: prod_eq_iff eq)
    have "gradient.flow 0 (?f t) ( - t) = ?f (t + ( - t))"
      by (rule gradient_flow_rebase[OF D[OF t]]) (simp add: D)
    then have "(a,b) = p" unfolding q' by (simp add: gradient_flow_stationary[OF stat])
    then have "a = fst p" by (metis fst_conv)
    with pe e show False by simp
  qed
  have speed: "m * (?x t - a) \<le> Fa (?x t) (?y t)" if t: "t \<le> 0" for t
  proof -
    let ?r = "?x t - a"
    let ?v = "(?y t - b)/?r"
    have r: "0 < ?r" "?r \<le> ?W" using above[OF t] p(3)[OF t] by auto
    have v: "lo \<le> ?v" "?v \<le> hi" using p(3)[OF t] r
      by (simp_all add: le_divide_eq divide_le_eq mult.commute)
    have b': "b + ?r * ?v = ?y t" using r by simp
    show ?thesis using rate[OF r v] unfolding b' by simp
  qed
  have exponential: "?x t - a \<le> ?W * exp (m * t)" if t: "t \<le> 0" for t
  proof -
    let ?h = "\<lambda>u. exp ( - m * u) * (?x u - a)"
    have "?h t \<le> ?h 0"
    proof (rule DERIV_nonneg_imp_nondecreasing[OF t])
      fix u assume u: "t \<le> u" "u \<le> 0"
      have dx: "(?x has_real_derivative Fa (?x u) (?y u)) (at u)"
        using gradient_flow_orbit[of "{u}" 0 p] D[OF u(2)] by (simp add: orbit_on_def Fa_def)
      have "(?h has_real_derivative exp ( - m * u) * (Fa (?x u) (?y u) - m * (?x u - a))) (at u)"
        by (auto intro!: derivative_eq_intros dx simp: algebra_simps)
      moreover have "0 \<le> exp ( - m * u) * (Fa (?x u) (?y u) - m * (?x u - a))"
        using speed[OF u(2)] by (intro mult_nonneg_nonneg) auto
      ultimately show "\<exists>d. (?h has_real_derivative d) (at u) \<and> 0 \<le> d" by blast
    qed
    then have "exp ( - m * t) * (?x t - a) \<le> ?W" using pe by simp
    then show ?thesis by (simp add: exp_minus divide_simps mult.commute)
  qed
  have exp0: "((\<lambda>t. exp (m * t)) \<longlongrightarrow> 0) at_bot"
    by (rule filterlim_compose[OF exp_at_bot filterlim_tendsto_pos_mult_at_bot[OF tendsto_const m filterlim_ident]])
  have lim_x: "(?x \<longlongrightarrow> a) at_bot"
  proof (rule tendsto_sandwich[where f="\<lambda>_. a" and h="\<lambda>t. a + ?W * exp (m * t)"])
    show "eventually (\<lambda>t. a \<le> ?x t) at_bot"
      using eventually_le_at_bot[of "0::real"] by eventually_elim (rule less_imp_le[OF above])
    show "eventually (\<lambda>t. ?x t \<le> a + ?W * exp (m * t)) at_bot"
          proof (rule eventually_mono[OF eventually_le_at_bot[of "0::real"]])
      fix t assume "t \<le> (0::real)"
      from exponential[OF this] show "?x t \<le> a + ?W * exp (m * t)" by linarith
    qed
    show "((\<lambda>_. a) \<longlongrightarrow> a) at_bot" by simp
    show "((\<lambda>t. a + ?W * exp (m * t)) \<longlongrightarrow> a) at_bot"
      using tendsto_add[OF tendsto_const[of a] tendsto_mult[OF tendsto_const[of ?W] exp0]] by simp
  qed
  have lim_y: "(?y \<longlongrightarrow> b) at_bot"
  proof (rule tendsto_sandwich[where f="\<lambda>t. b + (?x t - a) * lo" and h="\<lambda>t. b + (?x t - a) * hi"])
    show "eventually (\<lambda>t. b + (?x t - a) * lo \<le> ?y t) at_bot"
      by (rule eventually_mono[OF eventually_le_at_bot[of "0::real"]]) (drule p(3), simp)
    show "eventually (\<lambda>t. ?y t \<le> b + (?x t - a) * hi) at_bot"
      by (rule eventually_mono[OF eventually_le_at_bot[of "0::real"]]) (drule p(3), simp)
    have z: "((\<lambda>t. ?x t - a) \<longlongrightarrow> 0) at_bot"
      using tendsto_diff[OF lim_x tendsto_const[of a]] by simp
    show "((\<lambda>t. b + (?x t - a) * lo) \<longlongrightarrow> b) at_bot"
      using tendsto_add[OF tendsto_const[of b] tendsto_mult[OF z tendsto_const[of lo]]] by simp
    show "((\<lambda>t. b + (?x t - a) * hi) \<longlongrightarrow> b) at_bot"
      using tendsto_add[OF tendsto_const[of b] tendsto_mult[OF z tendsto_const[of hi]]] by simp
  qed
  have "(?f \<longlongrightarrow> (a,b)) at_bot" using tendsto_Pair[OF lim_x lim_y] by simp
  moreover have "\<forall>t\<le>0. a < ?x t" by (intro allI impI above)
  ultimately show ?thesis using p(1,2)
    by (intro exI[of _ p]) (simp add: mem_Times_iff)
qed

end

end
