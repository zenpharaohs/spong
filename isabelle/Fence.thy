(*  spong: barriers and cells -- an orbit cannot leave a region through a
    part of its boundary that the field crosses inward.  Complex_Main only.  *)

theory Fence
  imports Uphill
begin

text \<open>
  This theory is the analytic core of a checked trace. A traced branch is
  enclosed in a ladder of cells; the fences of a cell are crossed inward by the
  field, so an orbit in the cell can leave it only through its exit. Each
  hypothesis is a sign condition that an exact computation can discharge.
\<close>

section \<open>Barriers\<close>

text \<open>
  Finitely many functions of time start non-positive. Whenever one of them
  vanishes while all are non-positive, its derivative is negative. Then all of
  them stay non-positive.
\<close>

lemma barriers:
  fixes \<phi> \<phi>' :: "'i \<Rightarrow> real \<Rightarrow> real"
  assumes fin: "finite J"
    and d: "\<And>j t. j \<in> J \<Longrightarrow> t0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> (\<phi> j has_real_derivative \<phi>' j t) (at t)"
    and start: "\<And>j. j \<in> J \<Longrightarrow> \<phi> j t0 \<le> 0"
    and inward: "\<And>j t. j \<in> J \<Longrightarrow> t0 \<le> t \<Longrightarrow> t < T \<Longrightarrow> \<phi> j t = 0
        \<Longrightarrow> (\<And>k. k \<in> J \<Longrightarrow> \<phi> k t \<le> 0) \<Longrightarrow> \<phi>' j t < 0"
    and j: "j \<in> J" and t: "t0 \<le> t" "t \<le> T"
  shows "\<phi> j t \<le> 0"
proof -
  define good where "good u \<longleftrightarrow> (\<forall>k\<in>J. \<forall>s. t0 \<le> s \<and> s \<le> u \<longrightarrow> \<phi> k s \<le> 0)" for u
  define S where "S = {u. t0 \<le> u \<and> u \<le> T \<and> good u}"
  have t0T: "t0 \<le> T" using t by simp
  have "good t0" using start by (auto simp: good_def)
  then have t0S: "t0 \<in> S" using t0T by (simp add: S_def)
  have bdd: "bdd_above S" by (rule bdd_aboveI[of _ T]) (simp add: S_def)
  define \<tau> where "\<tau> = Sup S"
  have \<tau>_ge: "t0 \<le> \<tau>" unfolding \<tau>_def by (rule cSup_upper[OF t0S bdd])
  have \<tau>_le: "\<tau> \<le> T" unfolding \<tau>_def
    by (rule cSup_least) (use t0S in \<open>auto simp: S_def\<close>)
  text \<open>positivity and negativity persist nearby\<close>
  have near_pos: "\<exists>e>0. \<forall>s. \<bar>s - u\<bar> < e \<longrightarrow> 0 < \<phi> k s"
    if "k \<in> J" "t0 \<le> u" "u \<le> T" "0 < \<phi> k u" for k u
  proof -
    have "isCont (\<phi> k) u" by (rule DERIV_isCont[OF d[OF that(1,2,3)]])
    then have "\<phi> k \<midarrow>u\<rightarrow> \<phi> k u" by (simp add: isCont_def)
    from LIM_D[OF this that(4)]
    obtain e where e: "0 < e" "\<And>s. s \<noteq> u \<Longrightarrow> \<bar>s - u\<bar> < e \<Longrightarrow> \<bar>\<phi> k s - \<phi> k u\<bar> < \<phi> k u"
      by (auto simp: real_norm_def)
    have "0 < \<phi> k s" if "\<bar>s - u\<bar> < e" for s
    proof (cases "s = u")
      case True then show ?thesis using \<open>0 < \<phi> k u\<close> by simp
    next
      case False from e(2)[OF False that] show ?thesis by linarith
    qed
    with e(1) show ?thesis by blast
  qed
  have near_neg: "\<exists>e>0. \<forall>s. \<bar>s - u\<bar> < e \<longrightarrow> \<phi> k s < 0"
    if "k \<in> J" "t0 \<le> u" "u \<le> T" "\<phi> k u < 0" for k u
  proof -
    have "isCont (\<phi> k) u" by (rule DERIV_isCont[OF d[OF that(1,2,3)]])
    then have "\<phi> k \<midarrow>u\<rightarrow> \<phi> k u" by (simp add: isCont_def)
    moreover have "0 < - \<phi> k u" using that(4) by simp
    ultimately obtain e where e: "0 < e"
      "\<And>s. s \<noteq> u \<Longrightarrow> \<bar>s - u\<bar> < e \<Longrightarrow> \<bar>\<phi> k s - \<phi> k u\<bar> < - \<phi> k u"
      using LIM_D[of "\<phi> k" "\<phi> k u" u "- \<phi> k u"] by (auto simp: real_norm_def)
    have "\<phi> k s < 0" if "\<bar>s - u\<bar> < e" for s
    proof (cases "s = u")
      case True then show ?thesis using \<open>\<phi> k u < 0\<close> by simp
    next
      case False from e(2)[OF False that] show ?thesis by linarith
    qed
    with e(1) show ?thesis by blast
  qed
  text \<open>the supremum is attained\<close>
  have before: "\<phi> k s \<le> 0" if "k \<in> J" "t0 \<le> s" "s < \<tau>" for k s
  proof -
    from that(3) obtain u where "u \<in> S" "s < u"
      unfolding \<tau>_def using less_cSup_iff[OF _ bdd, of s] t0S by blast
    then show ?thesis using that(1,2) by (auto simp: S_def good_def)
  qed
  have at_\<tau>: "\<phi> k \<tau> \<le> 0" if k: "k \<in> J" for k
  proof (cases "\<tau> = t0")
    case True then show ?thesis using start[OF k] by simp
  next
    case False
    then have lt: "t0 < \<tau>" using \<tau>_ge by simp
    show ?thesis
    proof (rule ccontr)
      assume "\<not> \<phi> k \<tau> \<le> 0"
      then have "0 < \<phi> k \<tau>" by simp
      from near_pos[OF k \<tau>_ge \<tau>_le this]
      obtain e where e: "0 < e" "\<And>s. \<bar>s - \<tau>\<bar> < e \<Longrightarrow> 0 < \<phi> k s" by blast
      define s where "s = max t0 (\<tau> - e / 2)"
      have "t0 \<le> s" "s < \<tau>" "\<bar>s - \<tau>\<bar> < e" using lt e(1) by (auto simp: s_def)
      with before[OF k, of s] e(2)[of s] show False by simp
    qed
  qed
  have good\<tau>: "good \<tau>"
    unfolding good_def
  proof (intro ballI allI impI)
    fix k s assume k: "k \<in> J" and s: "t0 \<le> s \<and> s \<le> \<tau>"
    show "\<phi> k s \<le> 0"
    proof (cases "s = \<tau>")
      case True then show ?thesis using at_\<tau>[OF k] by simp
    next
      case False then show ?thesis using before[OF k, of s] s by simp
    qed
  qed
  have "\<tau> = T"
  proof (rule ccontr)
    assume "\<tau> \<noteq> T"
    then have \<tau>T: "\<tau> < T" using \<tau>_le by simp
    have each: "\<exists>e>0. \<forall>h. 0 < h \<and> h < e \<longrightarrow> \<phi> k (\<tau> + h) \<le> 0" if k: "k \<in> J" for k
    proof (cases "\<phi> k \<tau> = 0")
      case True
      have "\<phi>' k \<tau> < 0"
        by (rule inward[OF k \<tau>_ge \<tau>T True]) (rule at_\<tau>)
      from DERIV_neg_dec_right[OF d[OF k \<tau>_ge \<tau>_le] this]
      obtain e where "0 < e" "\<And>h. 0 < h \<Longrightarrow> h < e \<Longrightarrow> \<phi> k (\<tau> + h) < \<phi> k \<tau>" by blast
      then show ?thesis using True by (intro exI[of _ e]) (auto simp: less_imp_le)
    next
      case False
      then have "\<phi> k \<tau> < 0" using at_\<tau>[OF k] by simp
      from near_neg[OF k \<tau>_ge \<tau>_le this]
      obtain e where e: "0 < e" "\<And>s. \<bar>s - \<tau>\<bar> < e \<Longrightarrow> \<phi> k s < 0" by blast
      have "\<phi> k (\<tau> + h) \<le> 0" if "0 < h \<and> h < e" for h
        using e(2)[of "\<tau> + h"] that by (simp add: less_imp_le)
      with e(1) show ?thesis by blast
    qed
    then obtain ef where ef: "\<And>k. k \<in> J \<Longrightarrow> 0 < ef k"
      "\<And>k h. k \<in> J \<Longrightarrow> 0 < h \<Longrightarrow> h < ef k \<Longrightarrow> \<phi> k (\<tau> + h) \<le> 0"
      by metis
    have J_ne: "J \<noteq> {}" using j by auto
    define D where "D = Min (ef ` J)"
    have Dpos: "0 < D" unfolding D_def using fin J_ne ef(1) by (simp add: Min_gr_iff)
    have Dle: "D \<le> ef k" if "k \<in> J" for k
      unfolding D_def using fin that by (simp add: Min_le)
    define e where "e = min (D / 2) (T - \<tau>)"
    have e: "0 < e" "e < D" "\<tau> + e \<le> T" using Dpos \<tau>T by (auto simp: e_def)
    have "good (\<tau> + e)"
      unfolding good_def
    proof (intro ballI allI impI)
      fix k s assume k: "k \<in> J" and s: "t0 \<le> s \<and> s \<le> \<tau> + e"
      show "\<phi> k s \<le> 0"
      proof (cases "s \<le> \<tau>")
        case True then show ?thesis using good\<tau> k s by (auto simp: good_def)
      next
        case False
        then have "0 < s - \<tau>" "s - \<tau> < ef k" using s e(2) Dle[OF k] by auto
        from ef(2)[OF k this] show ?thesis by simp
      qed
    qed
    then have "\<tau> + e \<in> S" using \<tau>_ge e by (simp add: S_def)
    then have "\<tau> + e \<le> \<tau>" unfolding \<tau>_def by (rule cSup_upper[OF _ bdd])
    with e(1) show False by simp
  qed
  with good\<tau> j t show ?thesis by (auto simp: good_def)
qed

text \<open>Progress: a quantity whose rate is at least \<open>m\<close> gains at least \<open>m\<close> per unit time.\<close>

lemma progress:
  fixes \<psi> :: "real \<Rightarrow> real"
  assumes le: "t0 \<le> T"
    and d: "\<And>t. t0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> \<exists>y. (\<psi> has_real_derivative y) (at t) \<and> m \<le> y"
  shows "\<psi> t0 + m * (T - t0) \<le> \<psi> T"
proof -
  have "\<psi> t0 - m * t0 \<le> \<psi> T - m * T"
  proof (rule DERIV_nonneg_imp_nondecreasing[where f = "\<lambda>t. \<psi> t - m * t", OF le])
    fix t assume t: "t0 \<le> t" "t \<le> T"
    from d[OF t] obtain y where y: "(\<psi> has_real_derivative y) (at t)" "m \<le> y" by blast
    have "((\<lambda>t. \<psi> t - m * t) has_real_derivative y - m * 1) (at t)"
      by (rule DERIV_diff[OF y(1) DERIV_cmult[OF DERIV_ident]])
    with y(2) show "\<exists>z. ((\<lambda>t. \<psi> t - m * t) has_real_derivative z) (at t) \<and> 0 \<le> z"
      by (intro exI[of _ "y - m * 1"]) simp
  qed
  then show ?thesis by (simp add: algebra_simps)
qed

corollary dwell_bound:
  fixes \<psi> :: "real \<Rightarrow> real"
  assumes le: "t0 \<le> T" and m: "0 < m"
    and d: "\<And>t. t0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> \<exists>y. (\<psi> has_real_derivative y) (at t) \<and> m \<le> y"
    and M: "\<psi> T \<le> M"
  shows "T - t0 \<le> (M - \<psi> t0) / m"
proof -
  from progress[OF le d] M have "m * (T - t0) \<le> M - \<psi> t0" by simp
  then show ?thesis using m by (simp add: field_simps)
qed

text \<open>
  Launch. A quantity that tends to $0$ in backward time and decreases strictly
  is negative. With $Q$ a function that vanishes at a saddle and decreases along
  orbits near it, this is the cone condition: an orbit that leaves the saddle
  lies in the cone $\{Q < 0\}$.
\<close>

lemma decreasing_from_zero:
  fixes Q :: "real \<Rightarrow> real"
  assumes d: "\<And>t. t \<le> T \<Longrightarrow> \<exists>y. (Q has_real_derivative y) (at t) \<and> y < 0"
    and lim: "(Q \<longlongrightarrow> 0) at_bot"
    and t: "t \<le> T"
  shows "Q t < 0"
proof -
  have dec: "Q r < Q s" if "s < r" "r \<le> T" for s r
    by (rule DERIV_neg_imp_decreasing[OF that(1)]) (use that d in auto)
  have "Q (t - 1) \<le> 0"
  proof (rule tendsto_lowerbound[OF lim])
    show "eventually (\<lambda>s. Q (t - 1) \<le> Q s) at_bot"
      unfolding eventually_at_bot_linorder
    proof (intro exI[of _ "t - 1"] allI impI)
      fix s :: real assume "s \<le> t - 1"
      then show "Q (t - 1) \<le> Q s"
        using dec[of s "t - 1"] t by (cases "s = t - 1") auto
    qed
  qed simp
  moreover have "Q t < Q (t - 1)" using dec[of "t - 1" t] t by simp
  ultimately show ?thesis by simp
qed

section \<open>Cells of a planar flow\<close>

locale planar_flow =
  fixes f g :: "real \<Rightarrow> real \<Rightarrow> real"
begin

definition orbit_on :: "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> bool"
  where "orbit_on S a b \<longleftrightarrow> (\<forall>t\<in>S.
    (a has_real_derivative f (a t) (b t)) (at t) \<and>
    (b has_real_derivative g (a t) (b t)) (at t))"

text \<open>
  A cell is cut out by finitely many half-planes $\alpha_j a + \beta_j b + \gamma_j \le 0$,
  the fences, inside a region \<open>R\<close> that the orbit is known to occupy (between the
  entry and the exit of the cell). If the field crosses every fence strictly
  inward, an orbit that starts in the cell stays inside all the fences.
\<close>

theorem cell:
  fixes \<alpha> \<beta> \<gamma> :: "'i \<Rightarrow> real"
  assumes fin: "finite J"
    and orb: "orbit_on {t0..T} a b"
    and start: "\<And>j. j \<in> J \<Longrightarrow> \<alpha> j * a t0 + \<beta> j * b t0 + \<gamma> j \<le> 0"
    and region: "\<And>t. t0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> R (a t) (b t)"
    and inward: "\<And>j p q. j \<in> J \<Longrightarrow> R p q
        \<Longrightarrow> (\<And>k. k \<in> J \<Longrightarrow> \<alpha> k * p + \<beta> k * q + \<gamma> k \<le> 0)
        \<Longrightarrow> \<alpha> j * p + \<beta> j * q + \<gamma> j = 0
        \<Longrightarrow> \<alpha> j * f p q + \<beta> j * g p q < 0"
    and j: "j \<in> J" and t: "t0 \<le> t" "t \<le> T"
  shows "\<alpha> j * a t + \<beta> j * b t + \<gamma> j \<le> 0"
proof (rule barriers[where \<phi> = "\<lambda>j t. \<alpha> j * a t + \<beta> j * b t + \<gamma> j"
      and \<phi>' = "\<lambda>j t. \<alpha> j * f (a t) (b t) + \<beta> j * g (a t) (b t)"
      and J = J and ?t0.0 = t0 and T = T, OF fin _ _ _ j t])
  fix k s assume k: "k \<in> J" and s: "t0 \<le> s" "s \<le> T"
  from orb s have da: "(a has_real_derivative f (a s) (b s)) (at s)"
    and db: "(b has_real_derivative g (a s) (b s)) (at s)"
    by (auto simp: orbit_on_def)
  have "((\<lambda>t. \<alpha> k * a t + \<beta> k * b t + \<gamma> k) has_real_derivative
      \<alpha> k * f (a s) (b s) + \<beta> k * g (a s) (b s) + 0) (at s)"
    by (rule DERIV_add[OF DERIV_add[OF DERIV_cmult[OF da] DERIV_cmult[OF db]] DERIV_const])
  then show "((\<lambda>t. \<alpha> k * a t + \<beta> k * b t + \<gamma> k) has_real_derivative
      \<alpha> k * f (a s) (b s) + \<beta> k * g (a s) (b s)) (at s)" by simp
next
  fix k assume "k \<in> J"
  then show "\<alpha> k * a t0 + \<beta> k * b t0 + \<gamma> k \<le> 0" by (rule start)
next
  fix k s assume k: "k \<in> J" and s: "t0 \<le> s" "s < T"
    and z: "\<alpha> k * a s + \<beta> k * b s + \<gamma> k = 0"
    and all: "\<And>i. i \<in> J \<Longrightarrow> \<alpha> i * a s + \<beta> i * b s + \<gamma> i \<le> 0"
  have "R (a s) (b s)" using region[of s] s by simp
  from inward[OF k this all z]
  show "\<alpha> k * f (a s) (b s) + \<beta> k * g (a s) (b s) < 0" .
qed

text \<open>
  Fences as graphs. In a chart where the branch is a graph $q = h(p)$, the
  fences are the graphs $q = h(p) \pm e(p)$. If the field crosses both inward
  over a stretch $lo \le p \le hi$, an orbit that starts between them stays
  between them for as long as it is over the stretch. The two hypotheses are
  differential inequalities in the one variable $p$.
\<close>

theorem graph_funnel:
  fixes h h' e e' :: "real \<Rightarrow> real"
  assumes orb: "orbit_on {t0..T} p q"
    and dh: "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> (h has_real_derivative h' x) (at x)"
    and de: "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> (e has_real_derivative e' x) (at x)"
    and stretch: "\<And>t. t0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> lo \<le> p t \<and> p t \<le> hi"
    and start: "\<bar>q t0 - h (p t0)\<bar> \<le> e (p t0)"
    and upper: "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi
        \<Longrightarrow> g x (h x + e x) - (h' x + e' x) * f x (h x + e x) < 0"
    and lower: "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi
        \<Longrightarrow> 0 < g x (h x - e x) - (h' x - e' x) * f x (h x - e x)"
    and t: "t0 \<le> t" "t \<le> T"
  shows "\<bar>q t - h (p t)\<bar> \<le> e (p t)"
proof -
  define \<phi> where "\<phi> = (\<lambda>(up::bool) s.
      if up then q s - h (p s) - e (p s) else h (p s) - e (p s) - q s)"
  define \<phi>' where "\<phi>' = (\<lambda>(up::bool) s.
      if up then g (p s) (q s) - (h' (p s) + e' (p s)) * f (p s) (q s)
      else (h' (p s) - e' (p s)) * f (p s) (q s) - g (p s) (q s))"
  have both: "\<phi> up t \<le> 0" for up
  proof (rule barriers[where \<phi> = \<phi> and \<phi>' = \<phi>' and J = UNIV and ?t0.0 = t0 and T = T,
        OF _ _ _ _ _ t])
    show "finite (UNIV :: bool set)" by simp
    show "up \<in> UNIV" by simp
  next
    fix k s assume s: "t0 \<le> s" "s \<le> T"
    from orb s have dp: "(p has_real_derivative f (p s) (q s)) (at s)"
      and dq: "(q has_real_derivative g (p s) (q s)) (at s)"
      by (auto simp: orbit_on_def)
    from stretch[OF s] have ps: "lo \<le> p s" "p s \<le> hi" by auto
    have dhp: "((\<lambda>s. h (p s)) has_real_derivative h' (p s) * f (p s) (q s)) (at s)"
      by (rule DERIV_chain2[OF dh[OF ps] dp])
    have dep: "((\<lambda>s. e (p s)) has_real_derivative e' (p s) * f (p s) (q s)) (at s)"
      by (rule DERIV_chain2[OF de[OF ps] dp])
    show "(\<phi> k has_real_derivative \<phi>' k s) (at s)"
    proof (cases k)
      case True
      have "((\<lambda>s. q s - h (p s) - e (p s)) has_real_derivative
          g (p s) (q s) - h' (p s) * f (p s) (q s) - e' (p s) * f (p s) (q s)) (at s)"
        by (rule DERIV_diff[OF DERIV_diff[OF dq dhp] dep])
      then show ?thesis using True by (simp add: \<phi>_def \<phi>'_def algebra_simps)
    next
      case False
      have "((\<lambda>s. h (p s) - e (p s) - q s) has_real_derivative
          h' (p s) * f (p s) (q s) - e' (p s) * f (p s) (q s) - g (p s) (q s)) (at s)"
        by (rule DERIV_diff[OF DERIV_diff[OF dhp dep] dq])
      then show ?thesis using False by (simp add: \<phi>_def \<phi>'_def algebra_simps)
    qed
  next
    fix k show "\<phi> k t0 \<le> 0" using start by (cases k) (auto simp: \<phi>_def)
  next
    fix k s assume s: "t0 \<le> s" "s < T" and z: "\<phi> k s = 0"
    from stretch[of s] s have ps: "lo \<le> p s" "p s \<le> hi" by auto
    show "\<phi>' k s < 0"
    proof (cases k)
      case True
      with z have "q s = h (p s) + e (p s)" by (simp add: \<phi>_def)
      with upper[OF ps] True show ?thesis by (simp add: \<phi>'_def)
    next
      case False
      with z have "q s = h (p s) - e (p s)" by (simp add: \<phi>_def)
      with lower[OF ps] False show ?thesis by (simp add: \<phi>'_def)
    qed
  qed
  from both[of True] both[of False] show ?thesis by (simp add: \<phi>_def)
qed

end

text \<open>The spong field is a planar flow, so \<open>cell\<close> applies to its orbits.\<close>

lemma (in planar_field) orbit_on_flow:
  "orbit_on S a b \<longleftrightarrow>
    planar_flow.orbit_on (\<lambda>p q. 2 * B q - 2 * p * A q) (\<lambda>p q. 2 * p * B' q - p\<^sup>2 * A' q) S a b"
  by (simp add: orbit_on_def planar_flow.orbit_on_def)

section \<open>The sandwich between two loss levels\<close>

text \<open>
  For the descent flow the rungs of a cell can be level curves of $L$: every
  orbit crosses them downward, so they need no test. An orbit that starts at or
  below the level $c_0$ and is still at or above $c_1$ at time $T$ lies in the
  band $c_1 \le L \le c_0$ throughout. If the field crosses each fence strictly
  inward inside that band, the orbit stays inside the fences. This is the form
  the integration fan needs: neighbours started on one level curve are compared
  level by level.
\<close>

lemma (in descent) loss_antimono:
  assumes orb: "orbit_on {t0..T} a b" and s: "t0 \<le> s" "s \<le> t" "t \<le> T"
  shows "L (a t) (b t) \<le> L (a s) (b s)"
proof -
  have "- L (a s) (b s) \<le> - L (a t) (b t)"
  proof (rule DERIV_nonneg_imp_nondecreasing[where f = "\<lambda>r. - L (a r) (b r)", OF s(2)])
    fix r assume r: "s \<le> r" "r \<le> t"
    then have rS: "r \<in> {t0..T}" using s by simp
    let ?D = "- (2 * B (b r) - 2 * a r * A (b r))\<^sup>2
        - (2 * a r * B' (b r) - (a r)\<^sup>2 * A' (b r))\<^sup>2"
    have "((\<lambda>r. - L (a r) (b r)) has_real_derivative - ?D) (at r)"
      by (rule DERIV_minus[OF dissipation[OF orb rS]])
    moreover have "0 \<le> - ?D" by simp
    ultimately show "\<exists>y. ((\<lambda>r. - L (a r) (b r)) has_real_derivative y) (at r) \<and> 0 \<le> y"
      by blast
  qed
  then show ?thesis by simp
qed

theorem (in descent) level_band_cell:
  fixes \<alpha> \<beta> \<gamma> :: "'i \<Rightarrow> real"
  assumes fin: "finite J"
    and orb: "orbit_on {t0..T} a b"
    and start: "\<And>j. j \<in> J \<Longrightarrow> \<alpha> j * a t0 + \<beta> j * b t0 + \<gamma> j \<le> 0"
    and top: "L (a t0) (b t0) \<le> c0" and bottom: "c1 \<le> L (a T) (b T)"
    and inward: "\<And>j p q. j \<in> J \<Longrightarrow> c1 \<le> L p q \<Longrightarrow> L p q \<le> c0
        \<Longrightarrow> (\<And>k. k \<in> J \<Longrightarrow> \<alpha> k * p + \<beta> k * q + \<gamma> k \<le> 0)
        \<Longrightarrow> \<alpha> j * p + \<beta> j * q + \<gamma> j = 0
        \<Longrightarrow> \<alpha> j * (2 * B q - 2 * p * A q) + \<beta> j * (2 * p * B' q - p\<^sup>2 * A' q) < 0"
    and j: "j \<in> J" and t: "t0 \<le> t" "t \<le> T"
  shows "\<alpha> j * a t + \<beta> j * b t + \<gamma> j \<le> 0"
proof (rule planar_flow.cell[where f = "\<lambda>p q. 2 * B q - 2 * p * A q"
      and g = "\<lambda>p q. 2 * p * B' q - p\<^sup>2 * A' q"
      and R = "\<lambda>p q. c1 \<le> L p q \<and> L p q \<le> c0" and J = J and ?t0.0 = t0 and T = T
      and a = a and b = b, OF fin _ _ _ _ j t])
  show "planar_flow.orbit_on (\<lambda>p q. 2 * B q - 2 * p * A q)
      (\<lambda>p q. 2 * p * B' q - p\<^sup>2 * A' q) {t0..T} a b"
    using orb by (simp add: orbit_on_flow)
next
  fix k assume "k \<in> J"
  then show "\<alpha> k * a t0 + \<beta> k * b t0 + \<gamma> k \<le> 0" by (rule start)
next
  fix s assume s: "t0 \<le> s" "s \<le> T"
  have "L (a s) (b s) \<le> L (a t0) (b t0)"
    by (rule loss_antimono[OF orb _ s]) simp
  moreover have "L (a T) (b T) \<le> L (a s) (b s)"
    by (rule loss_antimono[OF orb s]) simp
  ultimately show "c1 \<le> L (a s) (b s) \<and> L (a s) (b s) \<le> c0"
    using top bottom by simp
next
  fix k p q assume k: "k \<in> J" and R: "c1 \<le> L p q \<and> L p q \<le> c0"
    and all: "\<And>i. i \<in> J \<Longrightarrow> \<alpha> i * p + \<beta> i * q + \<gamma> i \<le> 0"
    and z: "\<alpha> k * p + \<beta> k * q + \<gamma> k = 0"
  from R have "c1 \<le> L p q" "L p q \<le> c0" by auto
  from inward[OF k this all z]
  show "\<alpha> k * (2 * B q - 2 * p * A q) + \<beta> k * (2 * p * B' q - p\<^sup>2 * A' q) < 0" .
qed

end
