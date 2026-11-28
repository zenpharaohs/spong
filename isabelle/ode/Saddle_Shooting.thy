theory Saddle_Shooting
  imports Gradient_Flow
begin

context model
begin

lemma gradient_flow_stationary:
  assumes zero: "gradient_flow_field q = 0"
  shows "gradient.flow t0 q t = q"
proof -
  have d: "((\<lambda>t. q) has_vderiv_on (\<lambda>t. gradient_flow_field q)) UNIV"
    by (simp add: zero has_vderiv_on_def)
  show ?thesis
    by (rule gradient.maximal_existence_flowI(2)[OF d]) simp_all
qed

lemma gradient_flow_rebase:
  assumes s: "s \<in> gradient.existence_ivl 0 x"
    and u: "s+u \<in> gradient.existence_ivl 0 x"
  shows "gradient.flow 0 (gradient.flow 0 x s) u = gradient.flow 0 x (s+u)"
proof -
  let ?E = "gradient.existence_ivl 0 x"
  let ?w = "gradient.flow 0 x"
  have sol: "(?w solves_ode (\<lambda>_. gradient_flow_field)) ?E UNIV"
    by (rule gradient.flow_solves_ode) simp_all
  have iv: "is_interval ?E" by (rule gradient.is_interval_existence_ivl)
  have rebased: "?E \<subseteq> gradient.existence_ivl s (?w s)"
    "?w (s+u) = gradient.flow s (?w s) (s+u)"
    using gradient.maximal_existence_flow[OF sol refl iv s subset_UNIV] u by auto
  have shifted: "gradient.flow s (?w s) (s+u) = gradient.flow 0 (?w s) u"
    using gradient.flow_shift_autonomous1[OF subsetD[OF rebased(1) u]] by simp
  from rebased(2) shifted show ?thesis by simp
qed

text \<open>
  Normalize each approximate orbit to time zero at a compact exit set.
  Exit times tend to infinity by continuous dependence at the stationary
  point. A subsequential limit of exit points has a complete past in the
  closed launch region.
\<close>

theorem gradient_past_shooting:
  fixes x :: "nat \<Rightarrow> real \<times> real" and t :: "nat \<Rightarrow> real"
  assumes K: "compact K" and E: "compact E" and outside: "q \<notin> E"
    and seed: "(x \<longlonglongrightarrow> q)" and stationary: "gradient_flow_field q = 0"
    and t: "\<And>n. 0 \<le> t n"
    and reaches: "\<And>n. t n \<in> gradient.existence_ivl 0 (x n)"
    and exit: "\<And>n. gradient.flow 0 (x n) (t n) \<in> E"
    and stay: "\<And>n s. s \<in> {0..t n} \<Longrightarrow> gradient.flow 0 (x n) s \<in> K"
  shows "\<exists>p\<in>E. {..0} \<subseteq> gradient.existence_ivl 0 p \<and>
    (\<forall>u\<le>0. gradient.flow 0 p u \<in> K)"
proof -
  let ?y = "\<lambda>n. gradient.flow 0 (x n) (t n)"
  have seed_ivl: "{0..t n} \<subseteq> gradient.existence_ivl 0 (x n)" for n
    using gradient.closed_segment_subset_existence_ivl[OF reaches[of n]] t[of n]
    by (simp add: closed_segment_eq_real_ivl)
  have q_ivl: "UNIV \<subseteq> gradient.existence_ivl 0 q"
  proof -
    have d: "((\<lambda>t. q) has_vderiv_on (\<lambda>t. gradient_flow_field q)) UNIV"
      by (simp add: stationary has_vderiv_on_def)
    show ?thesis by (rule gradient.maximal_existence_flowI(1)[OF d]) simp_all
  qed
  have ne: "E \<noteq> {}" using exit[of 0] by auto
  have con: "continuous_on E (dist q)" by (intro continuous_intros)
  from continuous_attains_inf[OF E ne con]
  obtain w where w: "w \<in> E" "\<And>y. y \<in> E \<Longrightarrow> dist q w \<le> dist q y" by blast
  have "q \<noteq> w" using outside w(1) by blast
  then have sep: "0 < dist q w" by (rule dist_pos_lt)
  have large: "eventually (\<lambda>n. M \<le> t n) sequentially" for M :: real
  proof (cases "M \<le> 0")
    case True
    show ?thesis by (intro always_eventually allI order_trans[OF True t])
  next
    case False
    then have M: "0 \<le> M" by simp
    have mem: "M \<in> gradient.existence_ivl 0 q" using q_ivl by blast
    obtain d k where dk: "0 < d" "0 < k" and total: "ball q d \<subseteq> UNIV"
      and ex: "\<And>z. z \<in> ball q d \<Longrightarrow> M \<in> gradient.existence_ivl 0 z"
      and close: "\<And>s z. z \<in> ball q d \<Longrightarrow> s \<in> {0..M} \<Longrightarrow>
        dist (gradient.flow 0 q s) (gradient.flow 0 z s) \<le> dist q z * exp (k * \<bar>s - 0\<bar>)"
      by (rule gradient.global_right_existence_ivl_explicit[OF M mem]) blast
    have "0 < min d (dist q w / exp (k * M))" using dk sep by simp
    from tendstoD[OF seed this]
    show ?thesis
    proof eventually_elim
      fix n assume n: "dist (x n) q < min d (dist q w / exp (k * M))"
      show "M \<le> t n"
      proof (rule ccontr)
        assume "\<not> M \<le> t n"
        then have tn: "t n \<in> {0..M}" using t[of n] by simp
        have "x n \<in> ball q d" using n by (simp add: mem_ball dist_commute)
        from close[OF this tn] gradient_flow_stationary[OF stationary, of 0 "t n"] t[of n]
        have "dist q (?y n) \<le> dist q (x n) * exp (k * t n)" by simp
        also have "... \<le> dist q (x n) * exp (k * M)"
          by (intro mult_left_mono exp_le_cancel_iff[THEN iffD2] mult_left_mono) (use dk tn in auto)
        also have "... < dist q w" using n by (simp add: dist_commute field_simps)
        finally show False using w(2)[OF exit[of n]] by simp
      qed
    qed
  qed
  have all: "\<forall>n. ?y n \<in> E" using exit by simp
  obtain p r where p: "p \<in> E" and r: "strict_mono r" "(?y \<circ> r) \<longlonglongrightarrow> p"
    using seq_compactE[OF compact_imp_seq_compact[OF E] all] by blast
  let ?F = "gradient.flow 0 p"
  let ?J = "gradient.existence_ivl 0 p"
  have backward: "?F s \<in> K" if s: "s \<le> 0" "s \<in> ?J" for s
  proof -
    have c: "isCont (\<lambda>(z,u). gradient.flow 0 z u) (p,s)"
      by (rule gradient.flow_isCont_state_space[OF s(2)])
    have z: "((\<lambda>n. (?y (r n),s)) \<longlonglongrightarrow> (p,s))"
      using r(2) unfolding comp_def by (intro tendsto_intros)
    have lim: "((\<lambda>n. gradient.flow 0 (?y (r n)) s) \<longlonglongrightarrow> ?F s)"
      using isCont_tendsto_compose[OF c z] by simp
    have ev: "eventually (\<lambda>n. -s \<le> t (r n)) sequentially"
      by (rule eventually_subseq[OF r(1) large])
    have "eventually (\<lambda>n. gradient.flow 0 (?y (r n)) s \<in> K) sequentially"
      using ev
    proof eventually_elim
      fix n assume n: "-s \<le> t (r n)"
      have time: "t (r n)+s \<in> {0..t (r n)}" using n s by simp
      have rb: "gradient.flow 0 (?y (r n)) s = gradient.flow 0 (x (r n)) (t (r n)+s)"
        by (rule gradient_flow_rebase[OF reaches[of "r n"] subsetD[OF seed_ivl[of "r n"] time]])
      show "gradient.flow 0 (?y (r n)) s \<in> K" unfolding rb by (rule stay[OF time])
    qed
    from Lim_in_closed_set[OF compact_imp_closed[OF K] this _ lim] show ?thesis by simp
  qed
  have past: "{..0} \<subseteq> ?J"
  proof (rule gradient.subset_mem_compact_implies_subset_existence_interval[where K=K])
    fix u assume "u \<in> {..0}" "u \<in> ?J"
    then show "?F u \<in> K" by (simp add: backward)
  qed (use K in \<open>simp_all add: is_interval_def\<close>)
  have stays: "?F u \<in> K" if "u \<le> 0" for u
    by (rule backward[OF that]) (use past that in auto)
  show ?thesis by (intro bexI[of _ p] conjI allI impI p past) (erule stays)
qed

theorem gradient_compact_shooting:
  fixes x :: "nat \<Rightarrow> real \<times> real" and t :: "nat \<Rightarrow> real"
  assumes floor: "\<And>a b. m \<le> L a b"
    and K: "compact K" and E: "compact E" and outside: "q \<notin> E"
    and seed: "(x \<longlonglongrightarrow> q)" and stationary: "gradient_flow_field q = 0"
    and t: "\<And>n. 0 \<le> t n"
    and exit: "\<And>n. gradient.flow 0 (x n) (t n) \<in> E"
    and stay: "\<And>n s. s \<in> {0..t n} \<Longrightarrow> gradient.flow 0 (x n) s \<in> K"
  shows "\<exists>p\<in>E. gradient.existence_ivl 0 p = UNIV \<and>
    (\<forall>u\<le>0. gradient.flow 0 p u \<in> K)"
proof -
  have forward: "{0..} \<subseteq> gradient.existence_ivl 0 z" for z
    by (rule gradient_flow_forward_complete[OF floor])
  have reaches: "t n \<in> gradient.existence_ivl 0 (x n)" for n
    by (rule subsetD[OF forward[of "x n"]]) (simp add: t)
  from gradient_past_shooting[OF K E outside seed stationary t reaches exit stay]
  obtain p where p: "p \<in> E" "{..0} \<subseteq> gradient.existence_ivl 0 p"
    "\<forall>u\<le>0. gradient.flow 0 p u \<in> K" by blast
  have "gradient.existence_ivl 0 p = UNIV"
  proof (intro equalityI subset_UNIV subsetI)
    fix s :: real assume "s \<in> UNIV"
    show "s \<in> gradient.existence_ivl 0 p"
      using p(2) forward[of p] by (cases "s \<le> 0") (auto dest: subsetD)
  qed
  with p show ?thesis by blast
qed

end

end
