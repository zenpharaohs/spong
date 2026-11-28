theory Pocket3_D10_Exclusions
  imports Pocket3_D10_Barriers
begin

context model
begin

text \<open>A nonstationary gradient orbit with a zero-amplitude past limit has
  strictly lower loss at every finite time of its existence.\<close>

lemma past_roof_strict:
  assumes past: "{..0} \<subseteq> gradient.existence_ivl 0 z"
    and lim: "(gradient.flow 0 z \<longlongrightarrow> (0,r)) at_bot"
    and moving: "z \<noteq> (0,r)"
    and t: "t \<in> gradient.existence_ivl 0 z"
  shows "L (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t)) < C"
proof -
  let ?E = "gradient.existence_ivl 0 z"
  let ?q = "gradient.flow 0 z"
  let ?a = "fst \<circ> ?q"
  let ?b = "snd \<circ> ?q"
  let ?loss = "\<lambda>s. L (?a s) (?b s)"
  have nz: "gradient_flow_field z \<noteq> 0"
  proof
    assume zero: "gradient_flow_field z = 0"
    have f: "gradient.flow 0 z = (\<lambda>t. z)"
      by (rule ext) (rule gradient_flow_stationary[OF zero])
    have "((\<lambda>t::real. z) \<longlongrightarrow> (0,r)) at_bot"
      using lim unfolding f .
    then have "z = (0,r)" by (simp add: tendsto_const_iff)
    with moving show False by contradiction
  qed
  have nz_at: "gradient_flow_field (?q u) \<noteq> 0" if u: "u \<in> ?E" for u
  proof
    assume zero: "gradient_flow_field (?q u) = 0"
    have in_E: "u + (-u) \<in> ?E" using past by auto
    from gradient_flow_rebase[OF u in_E] gradient_flow_stationary[OF zero, of 0 "-u"]
    have "z = ?q u" by simp
    with nz zero show False by simp
  qed
  have orbit: "orbit_on {s..u} ?a ?b" if s: "s \<in> ?E" and u: "u \<in> ?E" and su: "s \<le> u" for s u
    using gradient_flow_orbit[OF gradient.segment_subset_existence_ivl[OF s u]] su
    by (simp add: comp_def closed_segment_eq_real_ivl)
  have mono: "?loss u \<le> ?loss s" if "s \<in> ?E" "u \<in> ?E" "s \<le> u" for s u
    by (rule loss_antimono[OF orbit[OF that] order_refl that(3) order_refl])
  have loss_lim: "(?loss \<longlongrightarrow> C) at_bot"
  proof -
    have a: "(?a \<longlongrightarrow> 0) at_bot" and b: "(?b \<longlongrightarrow> r) at_bot"
      using tendsto_fst[OF lim] tendsto_snd[OF lim] by (simp_all add: comp_def)
    have aA: "((\<lambda>s. pev pA (?b s)) \<longlongrightarrow> pev pA r) at_bot"
      by (rule isCont_tendsto_compose[OF pev_cont b])
    have bB: "((\<lambda>s. pev pB (?b s)) \<longlongrightarrow> pev pB r) at_bot"
      by (rule isCont_tendsto_compose[OF pev_cont b])
    have "((\<lambda>s. C - 2 * ?a s * pev pB (?b s) + (?a s)^2 * pev pA (?b s))
          \<longlongrightarrow> C - 2 * 0 * pev pB r + 0^2 * pev pA r) at_bot"
      by (intro tendsto_intros a aA bB)
    then show ?thesis by (simp add: L_def)
  qed
  have below_eq: "?loss u \<le> C" if u: "u \<in> ?E" for u
  proof -
    have "eventually (\<lambda>s. ?loss u \<le> ?loss s) at_bot"
    proof (rule eventually_at_bot_linorderI[of "min u 0"])
      fix s assume s: "s \<le> min u 0"
      then have "s \<in> ?E" using past by auto
      from mono[OF this u] s show "?loss u \<le> ?loss s" by simp
    qed
    from tendsto_le[OF _ loss_lim tendsto_const this] show ?thesis by simp
  qed
  let ?s = "min (t-1) 0"
  have s: "?s \<in> ?E" using past by auto
  have st: "?s < t" by simp
  have full: "{?s..t} \<subseteq> ?E"
    using gradient.segment_subset_existence_ivl[OF s t] st by (simp add: closed_segment_eq_real_ivl)
  have strict: "- ?loss ?s < - ?loss t"
  proof (rule DERIV_pos_imp_increasing[OF st])
    fix u assume u: "?s \<le> u" "u \<le> t"
    have mem: "u \<in> {?s..t}" using u by simp
    have e: "u \<in> ?E" by (rule subsetD[OF full mem])
    let ?D = "(Fa (?a u) (?b u))^2 + (Fb (?a u) (?b u))^2"
    from nz_at[OF e] have "0 < ?D"
      by (auto simp: gradient_flow_field_def comp_def zero_prod_def add_pos_nonneg add_nonneg_pos)
    moreover have "((\<lambda>s. - ?loss s) has_real_derivative ?D) (at u)"
      using DERIV_minus[OF dissipation[OF orbit[OF s t less_imp_le[OF st]] mem]]
      by (simp add: Fa_def Fb_def add.commute)
    ultimately show "\<exists>d. ((\<lambda>s. - ?loss s) has_real_derivative d) (at u) \<and> 0 < d" by blast
  qed
  with below_eq[OF s] show ?thesis unfolding comp_def by linarith
qed

end

context
  fixes A B :: "real list" and Lambda C sign :: real
begin

interpretation F: model "smul Lambda A" B C .
interpretation S: model "smul Lambda A" "smul sign B" C .

lemma signed_amplitude_loss:
  assumes "sign = 1 \<or> sign = -1"
  shows "S.L (sign * a) b = F.L a b"
  using assms by (auto simp: F.L_def S.L_def algebra_simps)

lemma signed_amplitude_orbit:
  assumes s: "sign = 1 \<or> sign = -1" and orb: "F.orbit_on I a b"
  shows "S.orbit_on I (\<lambda>t. sign * a t) b"
proof (unfold S.orbit_on_def, intro ballI conjI)
  fix t assume t: "t \<in> I"
  from orb t have d: "(a has_real_derivative F.Fa (a t) (b t)) (at t)"
    "(b has_real_derivative F.Fb (a t) (b t)) (at t)"
    by (auto simp: F.orbit_on_def F.Fa_def F.Fb_def)
  show "((\<lambda>t. sign * a t) has_real_derivative
     2 * pev (smul sign B) (b t) - 2 * (sign * a t) * pev (smul Lambda A) (b t)) (at t)"
    using DERIV_cmult[OF d(1), of sign] by (simp add: F.Fa_def algebra_simps)
  show "(b has_real_derivative
     2 * (sign * a t) * pev (pder (smul sign B)) (b t) -
     (sign * a t)^2 * pev (pder (smul Lambda A)) (b t)) (at t)"
    using d(2) s by (auto simp: planar_field.Fb_def wall_pder_smul algebra_simps)
qed

lemma checked_pocket_source:
  assumes ok: "pocket_barrier_ok A (smul sign B) l u v m"
    and sign: "sign = 1 \<or> sign = -1"
  shows "\<exists>!r. u < r \<and> r < v \<and> F.gradient_flow_field (0,r) = 0 \<and> F.hessian_det 0 r < 0"
proof -
  from ok have check: "root_ok 4 (smul sign B) u v False" "u < v"
    by (simp_all add: pocket_barrier_ok_def)
  from root_ok_sound[OF check] have unique: "\<exists>!r. u < r \<and> r < v \<and> pev (smul sign B) r = 0"
    and slope: "\<forall>r\<in>{u..v}. 0 < - pev (pder (smul sign B)) r" by simp_all
  have same: "(F.gradient_flow_field (0,r) = 0 \<and> F.hessian_det 0 r < 0) \<longleftrightarrow>
      pev (smul sign B) r = 0" if "u < r" "r < v" for r
  proof -
    have "0 < - pev (pder (smul sign B)) r" using slope that by auto
    then have "pev (pder B) r \<noteq> 0" by (auto simp: wall_pder_smul)
    then show ?thesis using sign
      by (auto simp: F.gradient_flow_field_def F.Fa_def F.Fb_def F.hessian_det_def zero_prod_def)
  qed
  from unique show ?thesis using same by blast
qed

text \<open>The launch is established on the past orbit itself. Its loss is
  below the roof by dissipation and uniqueness. Convergence to the source
  puts it below the amplitude cap while the sign of the source root selects
  the positive oriented amplitude on the decreasing-b side.\<close>

theorem checked_pocket_launch:
  assumes ok: "pocket_barrier_ok A (smul sign B) l u v m"
    and sign: "sign = 1 \<or> sign = -1" and p: "0 < Lambda"
    and root: "u < r" "r < v" "pev B r = 0"
    and past: "{..0} \<subseteq> F.gradient.existence_ivl 0 z"
    and lim: "(F.gradient.flow 0 z \<longlongrightarrow> (0,r)) at_bot"
    and moving: "z \<noteq> (0,r)"
  shows "(\<exists>T\<in>F.gradient.existence_ivl 0 z. snd (F.gradient.flow 0 z T) < r) \<Longrightarrow>
    eventually (\<lambda>t. 0 < sign * fst (F.gradient.flow 0 z t) \<and>
       sign * fst (F.gradient.flow 0 z t) < m / Lambda \<and>
       l < snd (F.gradient.flow 0 z t) \<and> snd (F.gradient.flow 0 z t) < r \<and>
       F.L (fst (F.gradient.flow 0 z t)) (snd (F.gradient.flow 0 z t)) < C) at_bot"
proof -
  let ?E = "F.gradient.existence_ivl 0 z"
  let ?q = "F.gradient.flow 0 z"
  let ?a = "\<lambda>t. fst (?q t)"
  let ?b = "\<lambda>t. snd (?q t)"
  let ?x = "\<lambda>t. sign * ?a t"
  let ?B = "smul sign B"
  from ok have c: "l < u" "u < v" "0 < m" "root_ok 4 ?B u v False" "pos_on 4 A l v"
    by (simp_all add: pocket_barrier_ok_def)
  have range: "l < r" using c(1) root by linarith
  have zero: "pev ?B r = 0" using root by simp
  have Ar: "0 < pev (smul Lambda A) r"
    using pos_on_sound[OF c(5) less_imp_le[OF range] less_imp_le[OF root(2)]] p by simp
  have cap: "0 < m / Lambda" using c(3) p by simp
  have loss: "F.L (?a t) (?b t) < C" if "t \<in> ?E" for t
    by (rule F.past_roof_strict[OF past lim moving that])
  have avoid: "?b t \<noteq> r" if t: "t \<in> ?E" for t
  proof
    assume eq: "?b t = r"
    have "0 \<le> (?a t)^2 * pev (smul Lambda A) r"
      using Ar by simp
    with loss[OF t] eq root(3) show False by (simp add: F.L_def)
  qed
  have seg: "{s..T} \<subseteq> ?E" if "s \<in> ?E" "T \<in> ?E" "s \<le> T" for s T
    using F.gradient.segment_subset_existence_ivl[OF that(1,2)] that(3)
    by (simp add: closed_segment_eq_real_ivl)
  have left_of_source: "?b s < r" if s: "s \<in> ?E" "s \<le> T" and T: "T \<in> ?E" "?b T < r" for s T
  proof (rule ccontr)
    assume "\<not> ?b s < r"
    then have lower: "- ?b s \<le> -r" using avoid[OF s(1)] by simp
    have upper: "-r \<le> - ?b T" using T(2) by simp
    have bder: "(?b has_real_derivative F.Fb (?a t) (?b t)) (at t)"
      if t: "t \<in> {s..T}" for t
      using F.gradient_flow_orbit[OF seg[OF s(1) T(1) s(2)]] t
      by (auto simp: F.orbit_on_def F.Fb_def)
    have cont: "continuous_on {s..T} (\<lambda>t. -?b t)"
    proof (rule continuous_at_imp_continuous_on, intro ballI)
      fix t assume "t \<in> {s..T}"
      then show "isCont (\<lambda>t. -?b t) t"
        by (rule DERIV_isCont[OF DERIV_minus[OF bder]])
    qed
    from IVT'[OF lower upper s(2) cont] obtain t where "t \<in> {s..T}" "?b t = r" by auto
    with seg[OF s(1) T(1) s(2)] avoid show False by blast
  qed
  have Blocal: "0 < pev ?B b" if b: "u < b" "b < r" for b
  proof -
    have d: "0 < - pev (pder ?B) x" if "b \<le> x" "x \<le> r" for x
      using root_ok_sound[OF c(4,2)] that b root by auto
    have "- pev ?B b < - pev ?B r"
    proof (rule DERIV_pos_imp_increasing[OF b(2)])
      fix x assume "b \<le> x" "x \<le> r"
      from d[OF this] DERIV_minus[OF pev_pder[of ?B x]]
      show "\<exists>y. ((\<lambda>x. -pev ?B x) has_real_derivative y) (at x) \<and> 0 < y" by blast
    qed
    with zero show ?thesis by linarith
  qed
  have al: "(?a \<longlongrightarrow> 0) at_bot" and bl: "(?b \<longlongrightarrow> r) at_bot"
    using tendsto_fst[OF lim] tendsto_snd[OF lim] by simp_all
  have xlim: "(?x \<longlongrightarrow> 0) at_bot"
    using tendsto_mult[OF tendsto_const[of sign] al] by simp
  have entry: "eventually (\<lambda>t. 0 < ?x t \<and> ?x t < m / Lambda \<and>
          l < ?b t \<and> ?b t < r \<and> F.L (?a t) (?b t) < C) at_bot"
    if T: "T \<in> ?E" "?b T < r" for T
  proof -
    have bclose: "eventually (\<lambda>t. u < ?b t) at_bot"
      using order_tendstoD(1)[OF bl root(1)] .
    have xclose: "eventually (\<lambda>t. ?x t < m / Lambda) at_bot"
      using order_tendstoD(2)[OF xlim cap] .
    have tsmall: "eventually (\<lambda>t. t \<le> min T 0) at_bot"
      by (rule eventually_at_bot_linorderI[of "min T 0"]) simp
    from bclose xclose tsmall show ?thesis
    proof eventually_elim
      fix t assume t: "u < ?b t" "?x t < m / Lambda" "t \<le> min T 0"
      have e: "t \<in> ?E" using past t by auto
      have b: "?b t < r" by (rule left_of_source[OF e _ T]) (use t in simp)
      have B: "0 < pev ?B (?b t)" by (rule Blocal[OF t(1) b])
      have bounds: "l \<le> ?b t" "?b t \<le> v" using c(1) root t b by linarith+
      have A: "0 \<le> pev (smul Lambda A) (?b t)"
        using pos_on_sound[OF c(5) bounds] p by simp
      have below: "S.L (?x t) (?b t) < C" using loss[OF e] signed_amplitude_loss[OF sign] by simp
      have "0 < ?x t"
      proof (rule ccontr)
        assume "\<not> 0 < ?x t"
        then have x: "?x t \<le> 0" by simp
        have "?x t * pev ?B (?b t) \<le> 0" by (rule mult_nonpos_nonneg[OF x less_imp_le[OF B]])
        moreover have "0 \<le> (?x t)^2 * pev (smul Lambda A) (?b t)" by (rule mult_nonneg_nonneg[OF _ A]) simp
        ultimately show False using below unfolding S.L_def by linarith
      qed
      with t b c(1) loss[OF e] show "0 < ?x t \<and> ?x t < m / Lambda \<and>
          l < ?b t \<and> ?b t < r \<and> F.L (?a t) (?b t) < C" by auto
    qed
  qed
  assume "\<exists>T\<in>?E. ?b T < r"
  with entry show "eventually (\<lambda>t. 0 < ?x t \<and> ?x t < m / Lambda \<and>
          l < ?b t \<and> ?b t < r \<and> F.L (?a t) (?b t) < C) at_bot" by blast
qed

theorem checked_pocket_exclusion:
  assumes ok: "pocket_barrier_ok A (smul sign B) l u v m"
    and sign: "sign = 1 \<or> sign = -1" and p: "0 < Lambda"
    and root: "u < r" "r < v" "pev B r = 0"
    and past: "{..0} \<subseteq> F.gradient.existence_ivl 0 z"
    and lim: "(F.gradient.flow 0 z \<longlongrightarrow> (0,r)) at_bot"
    and moving: "z \<noteq> (0,r)"
  shows "\<And>T. T \<in> F.gradient.existence_ivl 0 z \<Longrightarrow> l \<le> snd (F.gradient.flow 0 z T)"
proof -
  fix T assume T: "T \<in> F.gradient.existence_ivl 0 z"
  let ?E = "F.gradient.existence_ivl 0 z"
  let ?q = "F.gradient.flow 0 z"
  let ?a = "\<lambda>t. fst (?q t)"
  let ?b = "\<lambda>t. snd (?q t)"
  let ?x = "\<lambda>t. sign * ?a t"
  show "l \<le> ?b T"
  proof (cases "?b T < r")
    case False
    from ok have "l < u" by (simp add: pocket_barrier_ok_def)
    with False root show ?thesis by linarith
  next
    case True
    have left: "\<exists>T\<in>?E. ?b T < r" using T True by blast
    then have ev: "eventually (\<lambda>t. 0 < ?x t \<and> ?x t < m / Lambda \<and>
       l < ?b t \<and> ?b t < r \<and> F.L (?a t) (?b t) < C) at_bot"
      by (rule checked_pocket_launch[OF ok sign p root past lim moving])
    from ev obtain U where entry:
      "\<And>s. s \<le> U \<Longrightarrow> 0 < ?x s \<and> ?x s < m / Lambda \<and>
         l < ?b s \<and> ?b s < r \<and> F.L (?a s) (?b s) < C"
      unfolding eventually_at_bot_linorder by blast
    define s where "s = min U (min T 0)"
    have s: "s \<le> min T 0" "0 < ?x s" "?x s < m / Lambda"
      "l < ?b s" "?b s < r" "F.L (?a s) (?b s) < C"
      using entry[of s] by (auto simp: s_def min_def)
    have time: "s \<le> T" and E: "s \<in> ?E" using s past by auto
    have iv: "{s..T} \<subseteq> ?E"
      using F.gradient.segment_subset_existence_ivl[OF E T] time by (simp add: closed_segment_eq_real_ivl)
    have orb: "S.orbit_on {s..T} ?x ?b"
      by (rule signed_amplitude_orbit[OF sign F.gradient_flow_orbit[OF iv]])
    have roof: "S.L (?x s) (?b s) < C" using s(6) signed_amplitude_loss[OF sign] by simp
    have zero: "pev (smul sign B) r = 0" using root by simp
    show ?thesis
      by (rule checked_pocket_barrier(2)[OF ok p root(1,2) zero orb time
            less_imp_le[OF s(2)] less_imp_le[OF s(3)] less_imp_le[OF s(4)] less_imp_le[OF s(5)] roof])
  qed
qed

theorem checked_pocket_no_connection:
  assumes ok: "pocket_barrier_ok A (smul sign B) l u v m"
    and sign: "sign = 1 \<or> sign = -1" and p: "0 < Lambda"
    and root: "u < r" "r < v" "pev B r = 0"
    and past: "{..0} \<subseteq> F.gradient.existence_ivl 0 z"
    and lim: "(F.gradient.flow 0 z \<longlongrightarrow> (0,r)) at_bot"
    and moving: "z \<noteq> (0,r)"
    and future: "{0..} \<subseteq> F.gradient.existence_ivl 0 z"
    and target: "target < l"
  shows "\<not> ((\<lambda>t. snd (F.gradient.flow 0 z t)) \<longlongrightarrow> target) at_top"
proof
  assume tends: "((\<lambda>t. snd (F.gradient.flow 0 z t)) \<longlongrightarrow> target) at_top"
  have ev: "eventually (\<lambda>t. l \<le> snd (F.gradient.flow 0 z t)) at_top"
  proof (rule eventually_at_top_linorderI[of 0])
    fix t :: real assume "0 \<le> t"
    then have "t \<in> F.gradient.existence_ivl 0 z" using future by auto
    then show "l \<le> snd (F.gradient.flow 0 z t)"
      by (rule checked_pocket_exclusion[OF ok sign p root past lim moving])
  qed
  have "l \<le> target" by (rule tendsto_le[OF _ tends tendsto_const ev]) simp
  with target show False by simp
qed

end

lemma pocket_signs:
  "(-1::real) = 1 \<or> (-1::real) = -1"
  "(1::real) = 1 \<or> (1::real) = -1"
  by simp_all

lemmas pocket1_source = checked_pocket_source[OF pocket1_checked pocket_signs(1)]
lemmas pocket2_source = checked_pocket_source[OF pocket2_checked pocket_signs(2)]
lemmas pocket3_source = checked_pocket_source[OF pocket3_checked pocket_signs(1)]

lemmas pocket1_launch = checked_pocket_launch[OF pocket1_checked pocket_signs(1), where C=design_C]
lemmas pocket2_launch = checked_pocket_launch[OF pocket2_checked pocket_signs(2), where C=design_C]
lemmas pocket3_launch = checked_pocket_launch[OF pocket3_checked pocket_signs(1), where C=design_C]

lemmas pocket1_exclusion = checked_pocket_exclusion[OF pocket1_checked pocket_signs(1)]
lemmas pocket2_exclusion = checked_pocket_exclusion[OF pocket2_checked pocket_signs(2)]
lemmas pocket3_exclusion = checked_pocket_exclusion[OF pocket3_checked pocket_signs(1)]

text \<open>These target bounds are the upper bounds in the archived original-coordinate wall theorems.\<close>

lemma pocket_targets_below_cut:
  "target \<le> 591 / 10000000 \<Longrightarrow> target < (7 / 100000 :: real)"
  "target \<le> 19419 / 5000000 \<Longrightarrow> target < (19 / 2000 :: real)"
  "target \<le> 22467201 / 100000000 \<Longrightarrow> target < (3 / 4 :: real)"
  by linarith+

lemmas pocket1_no_connection =
  checked_pocket_no_connection[OF pocket1_checked pocket_signs(1) _ _ _ _ _ _ _ _ pocket_targets_below_cut(1)]
lemmas pocket2_no_connection =
  checked_pocket_no_connection[OF pocket2_checked pocket_signs(2) _ _ _ _ _ _ _ _ pocket_targets_below_cut(2)]
lemmas pocket3_no_connection =
  checked_pocket_no_connection[OF pocket3_checked pocket_signs(1) _ _ _ _ _ _ _ _ pocket_targets_below_cut(3)]

end
