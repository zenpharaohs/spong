theory Continuation
  imports Capture
begin

section \<open>Finite-time displacement of a descending orbit\<close>

context model
begin

text \<open>
  A trajectory of a gradient field whose loss is bounded below cannot
  escape to infinity in finite forward time. A bound on elapsed time and
  available loss decrease gives a bound on displacement, even if the
  sublevel component is unbounded.
\<close>

lemma orbit_displacement_support:
  assumes orb: "orbit_on {s..t} a b" and st: "s \<le> t"
  shows "2 * u * (a t - a s) + 2 * v * (b t - b s) \<le>
    L (a s) (b s) - L (a t) (b t) + (u^2 + v^2) * (t-s)"
proof -
  let ?h = "\<lambda>r. L (a r) (b r) + 2*u*a r + 2*v*b r - (u^2+v^2)*r"
  have "?h t \<le> ?h s"
  proof (rule DERIV_nonpos_imp_nonincreasing[OF st])
    fix r assume "s \<le> r" "r \<le> t"
    then have r: "r \<in> {s..t}" by simp
    let ?x = "Fa (a r) (b r)"
    let ?y = "Fb (a r) (b r)"
    have da: "(a has_real_derivative ?x) (at r)"
      and db: "(b has_real_derivative ?y) (at r)"
      using orb r by (simp_all add: orbit_on_def Fa_def Fb_def)
    have dL: "((\<lambda>r. L (a r) (b r)) has_real_derivative (- (?x^2) - ?y^2)) (at r)"
      using dissipation[OF orb r] by (simp add: Fa_def Fb_def)
    have d: "(?h has_real_derivative ((- (?x^2) - ?y^2) + 2*u*?x + 2*v*?y - (u^2+v^2))) (at r)"
      by (rule DERIV_diff[OF DERIV_add[OF DERIV_add[OF dL DERIV_cmult[OF da]]
        DERIV_cmult[OF db]] DERIV_cmult_Id])
    have le: "(- (?x^2) - ?y^2) + 2*u*?x + 2*v*?y - (u^2+v^2) \<le> 0"
    proof -
      have "0 \<le> (?x-u)^2 + (?y-v)^2" by simp
      moreover have "(?x-u)^2 + (?y-v)^2 = ?x^2 + ?y^2 - 2*u*?x - 2*v*?y + (u^2+v^2)"
        by (simp add: power2_eq_square algebra_simps)
      ultimately show ?thesis by linarith
    qed
    show "\<exists>y. (?h has_real_derivative y) (at r) \<and> y \<le> 0" using d le by blast
  qed
  then show ?thesis by (simp add: algebra_simps)
qed

theorem orbit_displacement_squared:
  assumes orb: "orbit_on {s..t} a b" and st: "s \<le> t"
  shows "(a t - a s)^2 + (b t - b s)^2 \<le> (t-s) * (L (a s) (b s) - L (a t) (b t))"
proof (cases "s = t")
  case True
  then show ?thesis by simp
next
  case False
  then have dt: "0 < t-s" using st by simp
  let ?d = "t-s"
  let ?u = "a t-a s"
  let ?v = "b t-b s"
  have e: "(2 * (?u/?d) * ?u + 2 * (?v/?d) * ?v) * ?d \<le>
    (L (a s) (b s) - L (a t) (b t) + ((?u/?d)^2 + (?v/?d)^2) * ?d) * ?d"
    by (rule mult_right_mono[OF orbit_displacement_support[OF orb st, of "?u/?d" "?v/?d"] less_imp_le[OF dt]])
  have cancel: "x / ?d * ?d = x" for x :: real using dt by simp
  have product: "2 * (x/?d) * x * ?d = 2 * x^2" for x :: real
  proof -
    have "2 * (x/?d) * x * ?d = 2 * x * ((x/?d) * ?d)" by (simp only: mult_ac)
    then show ?thesis by (simp only: cancel power2_eq_square)
  qed
  have l: "(2 * (?u/?d) * ?u + 2 * (?v/?d) * ?v) * ?d = 2 * (?u^2 + ?v^2)"
    by (simp only: distrib_right distrib_left product)
  have sq: "(x / ?d)^2 * ?d * ?d = x^2" for x :: real
    using arg_cong[OF cancel[of x], of "\<lambda>z. z^2"] by (simp only: power2_eq_square mult_ac)
  have r: "(L (a s) (b s) - L (a t) (b t) + ((?u/?d)^2 + (?v/?d)^2) * ?d) * ?d =
    (L (a s) (b s) - L (a t) (b t)) * ?d + (?u^2 + ?v^2)"
    by (simp only: distrib_right sq)
  from e[unfolded l r] show ?thesis by (simp add: mult.commute)
qed

corollary orbit_finite_time_bound:
  assumes orb: "orbit_on {s..<T} a b" and t: "s \<le> t" "t < T"
    and low: "\<And>r. s \<le> r \<Longrightarrow> r < T \<Longrightarrow> m \<le> L (a r) (b r)"
  shows "(a t-a s)^2 + (b t-b s)^2 \<le> (T-s) * (L (a s) (b s) - m)"
proof -
  have seg: "orbit_on {s..t} a b" by (rule orbit_on_subset[OF orb]) (use t in auto)
  have initial: "0 \<le> L (a s) (b s) - m" using low[of s] t by simp
  have step: "0 \<le> t-s" "t-s \<le> T-s" using t by simp_all
  have "(t-s) * (L (a s) (b s) - L (a t) (b t)) \<le> (t-s) * (L (a s) (b s) - m)"
    by (rule mult_left_mono) (use low[OF t] step in auto)
  also have "... \<le> (T-s) * (L (a s) (b s) - m)"
    by (rule mult_right_mono[OF step(2) initial])
  finally show ?thesis using orbit_displacement_squared[OF seg t(1)] by linarith
qed

lemma loss_bound_from_backbone:
  assumes A: "0 < pev pA b"
    and floor: "0 \<le> pev (psub (smul (C-m) pA) (pmul pB pB)) b"
  shows "m \<le> L a b"
proof -
  have low: "m \<le> C - (pev pB b)^2 / pev pA b"
    using A floor by (simp add: field_simps power2_eq_square algebra_simps)
  have "0 \<le> pev pA b * (a-a_star b)^2" using A by simp
  with low backbone_loss[OF less_imp_neq[OF A, symmetric], of a] show ?thesis by linarith
qed

lemma orbit_distance_squared:
  assumes run: "orbit_on {s..t} a b" and st: "s \<le> t"
  shows "(dist (a t,b t) (a s,b s))^2 \<le> (t-s) * (L (a s) (b s) - L (a t) (b t))"
  using orbit_displacement_squared[OF run st]
  by (simp add: dist_Pair_Pair dist_real_def)

theorem compact_backward_limit:
  assumes orbit: "orbit_on {..0} a b" and K: "compact K"
    and stay: "\<And>t. t \<le> 0 \<Longrightarrow> (a t,b t) \<in> K"
    and critical: "\<And>z. z \<in> K \<Longrightarrow> Fa (fst z) (snd z) = 0 \<Longrightarrow>
      Fb (fst z) (snd z) = 0 \<Longrightarrow> z = q"
  shows "((\<lambda>t. (a t,b t)) \<longlongrightarrow> q) at_bot"
proof -
  let ?z = "\<lambda>t. (a t,b t)"
  let ?L = "\<lambda>z. L (fst z) (snd z)"
  let ?V = "\<lambda>z. (Fa (fst z) (snd z))^2 + (Fb (fst z) (snd z))^2"
  let ?I = "(\<lambda>t. ?L (?z t)) ` {..0}"
  have inc: "?L (?z t) \<le> ?L (?z s)" if st: "s \<le> t" "t \<le> 0" for s t
  proof (rule DERIV_nonpos_imp_nonincreasing[OF st(1)])
    fix x assume "s \<le> x" "x \<le> t"
    then have "x \<in> {..0}" using st by auto
    then have d: "((\<lambda>t. L (a t) (b t)) has_real_derivative - (?V (?z x))) (at x)"
      using dissipation[OF orbit] by (simp add: Fa_def Fb_def)
    have le: "- (?V (?z x)) \<le> 0" by simp
    from d le show "\<exists>v. ((\<lambda>t. ?L (?z t)) has_real_derivative v) (at x) \<and> v \<le> 0"
      by (intro exI[of _ "- (?V (?z x))"] conjI) (simp_all only: fst_conv snd_conv)
  qed
  have ne: "K \<noteq> {}" using stay[of 0] by auto
  from continuous_attains_sup[OF K ne field_continuity(1)]
  obtain hi where hi: "\<And>z. z \<in> K \<Longrightarrow> ?L z \<le> hi" by blast
  from continuous_attains_inf[OF K ne field_continuity(1)]
  obtain lo where lo: "\<And>z. z \<in> K \<Longrightarrow> lo \<le> ?L z" by blast
  have bdd: "bdd_above ?I" unfolding bdd_above_def
  proof (intro exI[of _ hi] ballI)
    fix v assume "v \<in> ?I"
    then obtain t where "t \<le> 0" "v = ?L (?z t)" by blast
    then show "v \<le> hi" using hi[OF stay] by simp
  qed
  let ?M = "max 1 (hi-lo)"
  have M: "0 < ?M" by simp
  have diff: "?L (?z s) - ?L (?z t) \<le> ?M" if "s \<le> 0" "t \<le> 0" for s t
    using hi[OF stay[OF that(1)]] lo[OF stay[OF that(2)]] by linarith
  show ?thesis unfolding tendsto_iff eventually_at_bot_linorder
  proof (intro allI impI)
    fix e :: real assume e: "0 < e"
    let ?D = "{z\<in>K. e/2 \<le> dist z q}"
    have D: "compact ?D"
    proof -
      have "closed {z. e/2 \<le> dist z q}" by (intro closed_Collect_le continuous_intros)
      then show ?thesis using K by (simp add: Collect_conj_eq compact_Int_closed)
    qed
    show "\<exists>T. \<forall>t\<le>T. dist (?z t) q < e"
    proof (cases "?D = {}")
      case True
      show ?thesis
      proof (intro exI[of _ 0] allI impI)
        fix t :: real assume "t \<le> 0"
        with True stay[of t] have "dist (?z t) q < e/2" by force
        then show "dist (?z t) q < e" using e by linarith
      qed
    next
      case False
      from continuous_attains_inf[OF D False field_continuity(2)]
      obtain x where x: "x \<in> ?D" "\<And>z. z \<in> ?D \<Longrightarrow> ?V x \<le> ?V z" by blast
      have "x \<noteq> q" using x(1) e by auto
      then have "Fa (fst x) (snd x) \<noteq> 0 \<or> Fb (fst x) (snd x) \<noteq> 0"
        using critical[of x] x(1) by blast
      then have c: "0 < ?V x" by (auto intro: add_pos_nonneg add_nonneg_pos)
      define h where "h = e^2 / (4*?M)"
      have h: "0 < h" using M e unfolding h_def by simp
      have hm: "h * ?M = (e/2)^2" using M unfolding h_def by (simp add: field_simps power2_eq_square)
      have gt: "Sup ?I - ?V x*h < Sup ?I" using c h by simp
      then obtain r where r: "r \<le> 0" "Sup ?I - ?V x*h < ?L (?z r)"
        using less_cSup_iff[OF _ bdd, of "Sup ?I - ?V x*h"] by auto
      show ?thesis
      proof (intro exI[of _ "r-h"] allI impI)
        fix t :: real assume t: "t \<le> r-h"
        have tr: "t \<le> t+h" "t+h \<le> r" "t+h \<le> 0" using t r h by linarith+
        show "dist (?z t) q < e"
        proof (rule ccontr)
          assume far: "\<not> dist (?z t) q < e"
          have inside: "?z u \<in> ?D" if u: "t \<le> u" "u \<le> t+h" for u
          proof -
            have ran: "orbit_on {t..u} a b"
              by (rule orbit_on_subset[OF orbit]) (use u tr in auto)
            have le: "(dist (?z u) (?z t))^2 \<le> (u-t) * (?L (?z t) - ?L (?z u))"
              using orbit_distance_squared[OF ran u(1)] by simp
            have dec: "?L (?z u) \<le> ?L (?z t)"
              by (rule inc[OF u(1)]) (use u tr in linarith)
            have "(u-t) * (?L (?z t) - ?L (?z u)) \<le> h * ?M"
              by (rule mult_mono) (use u tr M dec diff[of t u] in auto)
            then have "(dist (?z u) (?z t))^2 \<le> h * ?M" using le by (rule order_trans[rotated])
            then have "dist (?z u) (?z t) \<le> e/2"
              using e hm by (simp add: power2_le_iff_abs_le)
            then have close: "dist (?z t) (?z u) \<le> e/2" by (subst dist_commute)
            have "e/2 \<le> dist (?z u) q"
              using dist_triangle[where x="?z t" and y="?z u" and z=q] far close by linarith
            then show ?thesis using stay[of u] u tr by auto
          qed
          let ?g = "\<lambda>u. ?L (?z u) + ?V x*u"
          have "?g (t+h) \<le> ?g t"
          proof (rule DERIV_nonpos_imp_nonincreasing[OF tr(1)])
            fix u assume u: "t \<le> u" "u \<le> t+h"
            have ut: "u \<in> {..0}" using u tr by simp
            have d: "(?g has_real_derivative (- ?V (?z u) + ?V x)) (at u)"
              using DERIV_add[OF dissipation[OF orbit ut] DERIV_cmult_Id, of "?V x"]
              by (simp add: Fa_def Fb_def)
            have "- ?V (?z u) + ?V x \<le> 0" using x(2)[OF inside[OF u]] by simp
            with d show "\<exists>w. (?g has_real_derivative w) (at u) \<and> w \<le> 0" by blast
          qed
          moreover have "?L (?z t) \<le> Sup ?I"
            using tr bdd by (intro cSup_upper) auto
          moreover have "?L (?z r) \<le> ?L (?z (t+h))" by (rule inc[OF tr(2) r(1)])
          ultimately show False using r(2) by (simp add: algebra_simps; linarith)
        qed
      qed
    qed
  qed
qed

end

end
