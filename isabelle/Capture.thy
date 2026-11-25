theory Capture
  imports Morse "HOL-Analysis.Elementary_Topology"
begin

context model
begin

lemma orbit_continuous:
  assumes "orbit_on S a b" "t \<in> S"
  shows "isCont a t" "isCont b t"
  using assms by (auto simp: orbit_on_def intro: DERIV_isCont)

lemma loss_nonincreasing:
  assumes orb: "orbit_on {t0..} a b" and ts: "t0 \<le> s" "s \<le> t"
  shows "L (a t) (b t) \<le> L (a s) (b s)"
proof (rule DERIV_nonpos_imp_nonincreasing[OF ts(2)])
  fix x assume "s \<le> x" "x \<le> t"
  then have "x \<in> {t0..}" using ts by auto
  from dissipation[OF orb this] show
    "\<exists>y. ((\<lambda>u. L (a u) (b u)) has_real_derivative y) (at x) \<and> y \<le> 0"
    by (intro exI conjI) auto
qed

lemma field_continuity:
  "continuous_on S (\<lambda>z. L (fst z) (snd z))"
  "continuous_on S (\<lambda>z. (Fa (fst z) (snd z))^2 + (Fb (fst z) (snd z))^2)"
proof -
  have p: "\<And>p. continuous_on UNIV (pev p)"
    by (intro continuous_at_imp_continuous_on ballI DERIV_isCont[OF pev_pder])
  have ev: "\<And>p. continuous_on S (\<lambda>z. pev p (snd z))"
  proof -
    fix p
    have "continuous_on (snd ` S) (pev p)"
      by (rule continuous_on_subset[OF p]) simp
    from continuous_on_compose[OF continuous_on_snd this] show
      "continuous_on S (\<lambda>z. pev p (snd z))" by (simp add: comp_def)
  qed
  show "continuous_on S (\<lambda>z. L (fst z) (snd z))"
    unfolding L_def by (intro continuous_intros ev)
  show "continuous_on S (\<lambda>z. (Fa (fst z) (snd z))^2 + (Fb (fst z) (snd z))^2)"
    unfolding Fa_def Fb_def by (intro continuous_intros ev)
qed

lemma compact_no_stay:
  assumes orb: "orbit_on {t0..} a b" and cp: "compact K"
    and free: "\<And>x y. (x,y) \<in> K \<Longrightarrow> Fa x y \<noteq> 0 \<or> Fb x y \<noteq> 0"
  shows "\<exists>t\<ge>t0. (a t,b t) \<notin> K"
proof (rule ccontr)
  assume no: "\<not> ?thesis"
  let ?F = "\<lambda>z. (Fa (fst z) (snd z))^2 + (Fb (fst z) (snd z))^2"
  let ?L = "\<lambda>z. L (fst z) (snd z)"
  have ne: "K \<noteq> {}" using no by blast
  from continuous_attains_inf[OF cp ne field_continuity(1)]
  obtain m where m: "\<And>z. z \<in> K \<Longrightarrow> m \<le> ?L z" by blast
  from continuous_attains_inf[OF cp ne field_continuity(2)]
  obtain z where z: "z \<in> K" "\<And>w. w \<in> K \<Longrightarrow> ?F z \<le> ?F w" by blast
  have pos: "0 < ?F z" using free[of "fst z" "snd z"] z(1) by (auto intro: add_pos_nonneg add_nonneg_pos)
  show False
  proof (rule no_stay[OF orb pos])
    fix t assume "t0 \<le> t"
    then have "(a t,b t) \<in> K" using no by blast
    from z(2)[OF this] m[OF this] show "?F z \<le> (Fa (a t) (b t))^2 + (Fb (a t) (b t))^2"
      "m \<le> L (a t) (b t)" by simp_all
  qed
qed

text \<open>
  On a compact trapping set with one critical point, a strict minimum of the
  loss, every forward orbit converges to that point. The loss separates the
  minimum from the complement of each of its neighbourhoods; dissipation
  prevents the orbit from staying in that complement for ever.
\<close>

theorem compact_capture:
  assumes orb: "orbit_on {t0..} a b" and compact: "compact K"
    and stay: "\<And>t. t0 \<le> t \<Longrightarrow> (a t,b t) \<in> K"
    and crit: "\<And>z. z \<in> K \<Longrightarrow> Fa (fst z) (snd z) = 0 \<Longrightarrow>
      Fb (fst z) (snd z) = 0 \<Longrightarrow> z = q"
    and min: "\<And>z. z \<in> K \<Longrightarrow> z \<noteq> q \<Longrightarrow> L (fst q) (snd q) < L (fst z) (snd z)"
  shows "((\<lambda>t. (a t,b t)) \<longlongrightarrow> q) at_top"
  unfolding tendsto_iff eventually_at_top_linorder
proof (intro allI impI)
  fix e :: real assume e: "0 < e"
  let ?F = "\<lambda>z. (Fa (fst z) (snd z))^2 + (Fb (fst z) (snd z))^2"
  let ?L = "\<lambda>z. L (fst z) (snd z)"
  let ?D = "{z\<in>K. e \<le> dist z q}"
  have D: "compact ?D"
  proof -
    have "closed {z. e \<le> dist z q}" by (intro closed_Collect_le continuous_intros)
    then show ?thesis using compact by (simp add: Collect_conj_eq compact_Int_closed)
  qed
  show "\<exists>T. \<forall>t\<ge>T. dist (a t,b t) q < e"
  proof (cases "?D = {}")
    case True
    then show ?thesis using stay by (intro exI[of _ t0]) fastforce
  next
    case False
    from continuous_attains_inf[OF D False field_continuity(1)]
    obtain y where y: "y \<in> ?D" "\<And>z. z \<in> ?D \<Longrightarrow> ?L y \<le> ?L z" by blast
    then have yl: "?L q < ?L y" using e by (intro min) auto
    let ?E = "{z\<in>K. ?L y \<le> ?L z}"
    have E: "compact ?E"
    proof -
      have "closed (?L -` {?L y..} \<inter> K)"
        by (rule continuous_on_closed_vimage[OF compact_imp_closed[OF compact], THEN iffD1, rule_format,
          OF field_continuity(1) closed_atLeast])
      moreover have "?E = K \<inter> (?L -` {?L y..} \<inter> K)" by auto
      ultimately show ?thesis using compact by (simp add: compact_Int_closed)
    qed
    have ne: "?E \<noteq> {}" using y by blast
    from continuous_attains_inf[OF E ne field_continuity(2)]
    obtain x where x: "x \<in> ?E" "\<And>z. z \<in> ?E \<Longrightarrow> ?F x \<le> ?F z" by blast
    have "x \<noteq> q" using x(1) yl by auto
    then have "Fa (fst x) (snd x) \<noteq> 0 \<or> Fb (fst x) (snd x) \<noteq> 0"
      using crit[of x] x(1) by blast
    then have cx: "0 < ?F x" by (auto intro: add_pos_nonneg add_nonneg_pos)
    have "\<exists>T\<ge>t0. L (a T) (b T) < ?L y"
    proof (rule ccontr)
      assume no: "\<not> ?thesis"
      show False
      proof (rule no_stay[OF orb cx])
        fix t assume t: "t0 \<le> t"
        then have "(a t,b t) \<in> ?E" using no stay by force
        then show "?F x \<le> (Fa (a t) (b t))^2 + (Fb (a t) (b t))^2" "?L y \<le> L (a t) (b t)"
          using x(2)[of "(a t,b t)"] by auto
      qed
    qed
    then obtain T where T: "t0 \<le> T" "L (a T) (b T) < ?L y" by blast
    show ?thesis
    proof (intro exI[of _ T] allI impI)
      fix t assume t: "T \<le> t"
      have "L (a t) (b t) < ?L y" using loss_nonincreasing[OF orb T(1) t] T by linarith
      then show "dist (a t,b t) q < e" using y(2)[of "(a t,b t)"] stay T t by force
    qed
  qed
qed

definition box_margin :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "box_margin al ah bl bh a b = max (max (al-a) (a-ah)) (max (bl-b) (b-bh))"

lemma box_margin_nonpos:
  "box_margin al ah bl bh a b \<le> 0 \<longleftrightarrow> al \<le> a \<and> a \<le> ah \<and> bl \<le> b \<and> b \<le> bh"
  by (simp add: box_margin_def algebra_simps)

lemma box_margin_neg:
  "box_margin al ah bl bh a b < 0 \<longleftrightarrow> al < a \<and> a < ah \<and> bl < b \<and> b < bh"
  by (simp add: box_margin_def algebra_simps)

lemma sublevel_box_trapping:
  assumes orb: "orbit_on {t0..} a b"
    and start: "box_margin al ah bl bh (a t0) (b t0) < 0" "L (a t0) (b t0) < c"
    and wall: "\<And>x y. box_margin al ah bl bh x y = 0 \<Longrightarrow> c \<le> L x y"
    and t: "t0 \<le> t"
  shows "box_margin al ah bl bh (a t) (b t) < 0"
proof (rule ccontr)
  assume no: "\<not> ?thesis"
  let ?d = "\<lambda>t. box_margin al ah bl bh (a t) (b t)"
  have ct: "\<And>u. t0 \<le> u \<Longrightarrow> u \<le> t \<Longrightarrow> isCont ?d u"
    using orbit_continuous[OF orb] by (auto simp: box_margin_def intro!: continuous_intros)
  obtain u where u: "t0 \<le> u" "u \<le> t" "?d u = 0"
    using IVT[of ?d t0 0 t] no ct t start by force
  from wall[OF u(3)] loss_nonincreasing[OF orb order_refl u(1)] start show False by linarith
qed

theorem sublevel_box_capture:
  assumes orb: "orbit_on {t0..} a b"
    and start: "box_margin al ah bl bh (a t0) (b t0) < 0" "L (a t0) (b t0) < c"
    and wall: "\<And>x y. box_margin al ah bl bh x y = 0 \<Longrightarrow> c \<le> L x y"
    and unique: "\<And>x y. box_margin al ah bl bh x y \<le> 0 \<Longrightarrow>
      Fa x y = 0 \<Longrightarrow> Fb x y = 0 \<Longrightarrow> (x,y) = q"
  shows "((\<lambda>t. (a t,b t)) \<longlongrightarrow> q) at_top"
proof -
  let ?K = "{al..ah} \<times> {bl..bh}"
  let ?L = "\<lambda>z. L (fst z) (snd z)"
  have K: "compact ?K" by (intro compact_Times compact_Icc)
  have startK: "(a t0,b t0) \<in> ?K" using start(1) by (auto simp: box_margin_neg)
  have minimum: "z = q" if z: "z \<in> ?K" "\<And>w. w \<in> ?K \<Longrightarrow> ?L z \<le> ?L w" for z
  proof -
    obtain x y where zz: "z = (x,y)" by (cases z)
    have l: "L x y < c" using z(2)[OF startK] start(2) unfolding zz by simp
    have b: "al < x" "x < ah" "bl < y" "y < bh"
      using z(1) zz wall[of x y] l box_margin_nonpos[of al ah bl bh x y] box_margin_neg[of al ah bl bh x y]
      by (auto simp: less_le)
    have va: "((\<lambda>u. L u y) has_real_derivative -Fa x y) (at x)"
      unfolding L_def Fa_def by (auto intro!: derivative_eq_intros simp: algebra_simps power2_eq_square)
    have vb: "((\<lambda>v. L x v) has_real_derivative -Fb x y) (at y)"
      unfolding L_def Fb_def by (auto intro!: derivative_eq_intros pev_pder simp: algebra_simps power2_eq_square)
    have fa: "-Fa x y = 0"
    proof (rule DERIV_local_min[OF va, of "min (x-al) (ah-x)"])
      show "0 < min (x-al) (ah-x)" using b by simp
      show "\<forall>u. \<bar>x-u\<bar> < min (x-al) (ah-x) \<longrightarrow> L x y \<le> L u y"
      proof (intro allI impI)
        fix u assume "\<bar>x-u\<bar> < min (x-al) (ah-x)"
        then have "(u,y) \<in> ?K" using b by (auto simp: abs_less_iff)
        then show "L x y \<le> L u y" using z(2) zz by fastforce
      qed
    qed
    have fb: "-Fb x y = 0"
    proof (rule DERIV_local_min[OF vb, of "min (y-bl) (bh-y)"])
      show "0 < min (y-bl) (bh-y)" using b by simp
      show "\<forall>v. \<bar>y-v\<bar> < min (y-bl) (bh-y) \<longrightarrow> L x y \<le> L x v"
      proof (intro allI impI)
        fix v assume "\<bar>y-v\<bar> < min (y-bl) (bh-y)"
        then have "(x,v) \<in> ?K" using b by (auto simp: abs_less_iff)
        then show "L x y \<le> L x v" using z(2) zz by fastforce
      qed
    qed
    show ?thesis unfolding zz
      by (rule unique) (use b fa fb in \<open>auto simp: box_margin_nonpos less_imp_le\<close>)
  qed
  have ne: "?K \<noteq> {}" using startK by blast
  from continuous_attains_inf[OF K ne field_continuity(1)]
  obtain z where z: "z \<in> ?K" "\<And>w. w \<in> ?K \<Longrightarrow> ?L z \<le> ?L w" by blast
  have eq: "z = q" by (rule minimum[OF z])
  show ?thesis
  proof (rule compact_capture[OF orb K])
    fix t assume "t0 \<le> t"
    from sublevel_box_trapping[OF orb start wall this] show "(a t,b t) \<in> ?K"
      by (auto simp: box_margin_neg less_imp_le)
  next
    fix x assume x: "x \<in> ?K" "Fa (fst x) (snd x) = 0" "Fb (fst x) (snd x) = 0"
    then show "x = q" using unique[of "fst x" "snd x"] by (cases x) (auto simp: box_margin_nonpos)
  next
    fix x assume x: "x \<in> ?K" "x \<noteq> q"
    have "\<not> ?L x \<le> ?L z"
    proof
      assume le: "?L x \<le> ?L z"
      have "x = q"
      proof (rule minimum[OF x(1)])
        fix w assume w: "w \<in> ?K"
        show "?L x \<le> ?L w" by (rule order_trans[OF le z(2)[OF w]])
      qed
      with x show False by simp
    qed
    then show "?L q < ?L x" using eq by simp
  qed
qed

end

end
