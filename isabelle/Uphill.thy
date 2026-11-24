(*  spong: the drift identity and the chain inequality
    (note/uphill-lemma.tex, Section 9).  Needs Complex_Main only.  *)

theory Uphill
  imports Complex_Main
begin

text \<open>
  This theory checks Section 9 of the note \<^verbatim>\<open>note/uphill-lemma.tex\<close>: the drift
  identity (Proposition 9.1), its monotone form (Remark 9.4) and the chain
  inequality (Proposition 9.2), together with the symmetric form of the flow and
  the dissipation of $L$ that the section quotes. It imports only
  \<^verbatim>\<open>Complex_Main\<close>.
\<close>

section \<open>Two facts about real functions\<close>

text \<open>First arrival at a level, and the last departure before it.\<close>

lemma first_last_crossing:
  fixes p :: "real \<Rightarrow> real"
  assumes cont: "continuous_on {t0..T} p"
    and xy: "x < y"
    and start: "p t0 \<le> x"
    and finish: "p T = y"
    and le: "t0 \<le> T"
  obtains tx ty where "t0 \<le> tx" "tx < ty" "ty \<le> T" "p tx = x" "p ty = y"
    "\<And>t. tx < t \<Longrightarrow> t < ty \<Longrightarrow> x < p t \<and> p t < y"
proof -
  define Sy where "Sy = {t \<in> {t0..T}. p t = y}"
  have "Sy = p -` {y} \<inter> {t0..T}" by (auto simp: Sy_def)
  then have "closed Sy"
    using cont continuous_on_closed_vimage[of "{t0..T}" p] by auto
  then have "compact ({t0..T} \<inter> Sy)" by (intro compact_Int_closed) auto
  moreover have "{t0..T} \<inter> Sy = Sy" by (auto simp: Sy_def)
  ultimately have "compact Sy" by simp
  moreover have "T \<in> Sy" using le finish by (simp add: Sy_def)
  ultimately obtain ty where ty: "ty \<in> Sy" and ty_min: "\<And>t. t \<in> Sy \<Longrightarrow> ty \<le> t"
    using compact_attains_inf[of Sy] by blast
  have ty_in: "t0 \<le> ty" "ty \<le> T" and pty: "p ty = y"
    using ty by (auto simp: Sy_def)
  have t0_lt: "t0 < ty"
    using ty_in pty start xy by (cases "ty = t0") auto
  have below: "p t < y" if lt: "t0 \<le> t" "t < ty" for t
  proof (rule ccontr)
    assume "\<not> p t < y"
    then have "y \<le> p t" by simp
    moreover have "p t0 \<le> y" using start xy by simp
    moreover have "continuous_on {t0..t} p"
      using cont lt ty_in by (auto intro: continuous_on_subset)
    ultimately obtain s where s: "t0 \<le> s" "s \<le> t" "p s = y"
      using IVT'[of p t0 y t] lt by blast
    then have "s \<in> Sy" using lt ty_in by (simp add: Sy_def)
    from ty_min[OF this] s lt show False by simp
  qed
  define Sx where "Sx = {t \<in> {t0..ty}. p t = x}"
  have contx: "continuous_on {t0..ty} p"
    using cont ty_in by (auto intro: continuous_on_subset)
  have "Sx = p -` {x} \<inter> {t0..ty}" by (auto simp: Sx_def)
  then have "closed Sx"
    using contx continuous_on_closed_vimage[of "{t0..ty}" p] by auto
  then have "compact ({t0..ty} \<inter> Sx)" by (intro compact_Int_closed) auto
  moreover have "{t0..ty} \<inter> Sx = Sx" by (auto simp: Sx_def)
  ultimately have "compact Sx" by simp
  moreover have "Sx \<noteq> {}"
  proof -
    have "x \<le> p ty" using pty xy by simp
    then obtain s where "t0 \<le> s" "s \<le> ty" "p s = x"
      using IVT'[of p t0 x ty] start t0_lt contx by auto
    then show ?thesis by (auto simp: Sx_def)
  qed
  ultimately obtain tx where tx: "tx \<in> Sx" and tx_max: "\<And>t. t \<in> Sx \<Longrightarrow> t \<le> tx"
    using compact_attains_sup[of Sx] by blast
  have tx_in: "t0 \<le> tx" "tx \<le> ty" and ptx: "p tx = x"
    using tx by (auto simp: Sx_def)
  have tx_lt: "tx < ty"
    using tx_in ptx pty xy by (cases "tx = ty") auto
  have above: "x < p t" if lt: "tx < t" "t < ty" for t
  proof (rule ccontr)
    assume "\<not> x < p t"
    then have "p t \<le> x" by simp
    moreover have "x \<le> p ty" using pty xy by simp
    moreover have "continuous_on {t..ty} p"
      using contx lt tx_in by (auto intro: continuous_on_subset)
    ultimately obtain s where s: "t \<le> s" "s \<le> ty" "p s = x"
      using IVT'[of p t x ty] lt by auto
    then have "s \<in> Sx" using lt tx_in by (simp add: Sx_def)
    from tx_max[OF this] s lt show False by simp
  qed
  show ?thesis
  proof (rule that[of tx ty])
    show "t0 \<le> tx" "tx < ty" "ty \<le> T" "p tx = x" "p ty = y"
      using tx_in tx_lt ty_in ptx pty by auto
    show "x < p t \<and> p t < y" if "tx < t" "t < ty" for t
      using above[OF that] below[of t] that tx_in by auto
  qed
qed

text \<open>The sign of a derivative at a one-sided extremum.\<close>

lemma deriv_nonneg_left:
  fixes f :: "real \<Rightarrow> real"
  assumes d: "(f has_real_derivative D) (at t)"
    and c: "c < t"
    and le: "\<And>s. c < s \<Longrightarrow> s < t \<Longrightarrow> f s \<le> f t"
  shows "0 \<le> D"
proof (rule ccontr)
  assume "\<not> 0 \<le> D"
  then have "D < 0" by simp
  from DERIV_neg_dec_left[OF d this]
  obtain e where e: "0 < e" "\<And>h. 0 < h \<Longrightarrow> h < e \<Longrightarrow> f t < f (t - h)" by blast
  from field_lbound_gt_zero[OF e(1), of "t - c"] c
  obtain h where h: "0 < h" "h < e" "h < t - c" by auto
  then have h': "c < t - h" "t - h < t" by auto
  from e(2)[OF h(1,2)] le[OF h'] show False by simp
qed

lemma deriv_nonneg_right:
  fixes f :: "real \<Rightarrow> real"
  assumes d: "(f has_real_derivative D) (at t)"
    and c: "t < c"
    and le: "\<And>s. t < s \<Longrightarrow> s < c \<Longrightarrow> f t \<le> f s"
  shows "0 \<le> D"
proof (rule ccontr)
  assume "\<not> 0 \<le> D"
  then have "D < 0" by simp
  from DERIV_neg_dec_right[OF d this]
  obtain e where e: "0 < e" "\<And>h. 0 < h \<Longrightarrow> h < e \<Longrightarrow> f t > f (t + h)" by blast
  from field_lbound_gt_zero[OF e(1), of "c - t"] c
  obtain h where h: "0 < h" "h < e" "h < c - t" by auto
  then have h': "t < t + h" "t + h < c" by auto
  from e(2)[OF h(1,2)] le[OF h'] show False by simp
qed

section \<open>The planar field\<close>

text \<open>
  The flow is
  \[ \dot a = 2B(b) - 2aA(b), \qquad \dot b = 2aB'(b) - a^2A'(b). \]
  Nothing in this section uses that $A'$ and $B'$ are the derivatives of $A$ and
  $B$: they are four arbitrary real functions. Below, \<open>N\<close> is $N = A'B - 2B'A$,
  \<open>a_star\<close> is the backbone $a^* = B/A$ (the $a$-nullcline) and \<open>a_null\<close> is the
  $b$-nullcline $a_n = 2B'/A'$. An orbit on a set of times is a pair of functions
  with derivatives there that satisfy the two equations.
\<close>

locale planar_field =
  fixes A B A' B' :: "real \<Rightarrow> real"
begin

definition N :: "real \<Rightarrow> real"
  where "N z = A' z * B z - 2 * B' z * A z"

definition a_star :: "real \<Rightarrow> real"
  where "a_star z = B z / A z"

definition a_null :: "real \<Rightarrow> real"
  where "a_null z = 2 * B' z / A' z"

definition orbit_on :: "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> bool"
  where "orbit_on S a b \<longleftrightarrow> (\<forall>t\<in>S.
    (a has_real_derivative 2 * B (b t) - 2 * a t * A (b t)) (at t) \<and>
    (b has_real_derivative 2 * a t * B' (b t) - (a t)\<^sup>2 * A' (b t)) (at t))"

subsection \<open>The two nullclines\<close>

text \<open>
  With $w = a - a^*(b)$ and $v = a - a_n(b)$ the flow is $\dot a = -2Aw$ and
  $\dot b = -aA'v$, and the nullclines differ by $a^* - a_n = N/(AA')$.
\<close>

lemma a_dot_form:
  assumes "A z \<noteq> 0"
  shows "2 * B z - 2 * c * A z = - 2 * A z * (c - a_star z)"
  using assms by (simp add: a_star_def field_simps)

lemma b_dot_form:
  assumes "A' z \<noteq> 0"
  shows "2 * c * B' z - c\<^sup>2 * A' z = - c * A' z * (c - a_null z)"
  using assms by (simp add: a_null_def field_simps power2_eq_square)

lemma null_gap:
  assumes "A z \<noteq> 0" "A' z \<noteq> 0"
  shows "N z / A' z = A z * (a_star z - a_null z)"
  using assms by (simp add: N_def a_star_def a_null_def field_simps)

subsection \<open>Proposition 9.1: the drift of J\<close>

proposition drift:
  assumes orb: "orbit_on S a b" and t: "t \<in> S"
    and nz: "A' (b t) \<noteq> 0"
    and Phi: "(\<Phi> has_real_derivative 4 * A (b t) / A' (b t)) (at (b t))"
  shows "((\<lambda>s. (a s)\<^sup>2 - \<Phi> (b s)) has_real_derivative
          4 * a t * N (b t) / A' (b t)) (at t)"
proof -
  let ?da = "2 * B (b t) - 2 * a t * A (b t)"
  let ?db = "2 * a t * B' (b t) - (a t)\<^sup>2 * A' (b t)"
  from orb t have da: "(a has_real_derivative ?da) (at t)"
    and db: "(b has_real_derivative ?db) (at t)"
    by (auto simp: orbit_on_def)
  have d1: "((\<lambda>s. (a s)\<^sup>2) has_real_derivative 2 * a t * ?da) (at t)"
    using DERIV_power[OF da, of 2] by (simp add: mult_ac)
  have d2: "((\<lambda>s. \<Phi> (b s)) has_real_derivative (4 * A (b t) / A' (b t)) * ?db) (at t)"
    by (rule DERIV_chain2[OF Phi db])
  have "((\<lambda>s. (a s)\<^sup>2 - \<Phi> (b s)) has_real_derivative
          2 * a t * ?da - (4 * A (b t) / A' (b t)) * ?db) (at t)"
    by (rule DERIV_diff[OF d1 d2])
  moreover have "2 * a t * ?da - (4 * A (b t) / A' (b t)) * ?db = 4 * a t * N (b t) / A' (b t)"
    using nz by (simp add: N_def field_simps power2_eq_square)
  ultimately show ?thesis by simp
qed

corollary drift_gap:
  assumes orb: "orbit_on S a b" and t: "t \<in> S"
    and nz: "A' (b t) \<noteq> 0" and Anz: "A (b t) \<noteq> 0"
    and Phi: "(\<Phi> has_real_derivative 4 * A (b t) / A' (b t)) (at (b t))"
  shows "((\<lambda>s. (a s)\<^sup>2 - \<Phi> (b s)) has_real_derivative
          4 * a t * A (b t) * (a_star (b t) - a_null (b t))) (at t)"
    and "((\<lambda>s. (a s)\<^sup>2 - \<Phi> (b s)) has_real_derivative
          4 * a t * A (b t) * ((a t - a_null (b t)) - (a t - a_star (b t)))) (at t)"
proof -
  have "4 * a t * N (b t) / A' (b t) = 4 * a t * A (b t) * (a_star (b t) - a_null (b t))"
    using Anz nz by (simp add: N_def a_star_def a_null_def field_simps)
  with drift[OF orb t nz Phi]
  show "((\<lambda>s. (a s)\<^sup>2 - \<Phi> (b s)) has_real_derivative
          4 * a t * A (b t) * (a_star (b t) - a_null (b t))) (at t)"
    by simp
  then show "((\<lambda>s. (a s)\<^sup>2 - \<Phi> (b s)) has_real_derivative
          4 * a t * A (b t) * ((a t - a_null (b t)) - (a t - a_star (b t)))) (at t)"
    by simp
qed

text \<open>
  Remark 9.4: over a strip where $N/A'$ has one sign, $a^2 - \Phi(b)$ is monotone
  along every orbit with $a > 0$, whichever way $b$ moves.
\<close>

lemma drift_monotone:
  fixes s :: real
  assumes le: "t1 \<le> t2"
    and orb: "orbit_on {t1..t2} a b"
    and apos: "\<And>t. t1 \<le> t \<Longrightarrow> t \<le> t2 \<Longrightarrow> 0 < a t"
    and inI: "\<And>t. t1 \<le> t \<Longrightarrow> t \<le> t2 \<Longrightarrow> l < b t \<and> b t < r"
    and nz: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> A' z \<noteq> 0"
    and sgn: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> 0 \<le> s * (N z / A' z)"
    and Phi: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> (\<Phi> has_real_derivative 4 * A z / A' z) (at z)"
  shows "s * ((a t1)\<^sup>2 - \<Phi> (b t1)) \<le> s * ((a t2)\<^sup>2 - \<Phi> (b t2))"
proof (rule DERIV_nonneg_imp_nondecreasing[OF le])
  fix t assume t: "t1 \<le> t" "t \<le> t2"
  then have tS: "t \<in> {t1..t2}" by simp
  from inI[OF t] have bI: "l < b t" "b t < r" by auto
  have "((\<lambda>u. (a u)\<^sup>2 - \<Phi> (b u)) has_real_derivative 4 * a t * N (b t) / A' (b t)) (at t)"
    by (rule drift[OF orb tS nz[OF bI] Phi[OF bI]])
  then have "((\<lambda>u. s * ((a u)\<^sup>2 - \<Phi> (b u))) has_real_derivative
      s * (4 * a t * N (b t) / A' (b t))) (at t)"
    by (rule DERIV_cmult)
  moreover have "0 \<le> s * (4 * a t * N (b t) / A' (b t))"
  proof -
    have "0 \<le> 4 * a t" using apos[OF t] by simp
    then have "0 \<le> (4 * a t) * (s * (N (b t) / A' (b t)))"
      using sgn[OF bI] by (rule mult_nonneg_nonneg)
    then show ?thesis by (simp add: mult_ac)
  qed
  ultimately show "\<exists>y. ((\<lambda>u. s * ((a u)\<^sup>2 - \<Phi> (b u))) has_real_derivative y) (at t) \<and> 0 \<le> y"
    by blast
qed

subsection \<open>Proposition 9.2: the chain inequality\<close>

text \<open>
  Here \<open>su\<close> and \<open>sA\<close> are the signs $\sigma_u$ and $\sigma_A$ of the note, the
  interval $I$ is $(l, r)$, and \<open>\<Phi>\<close> is any antiderivative of $4A/A'$ on it. The
  hypothesis $\sigma_u N \ge 0$ stands for $\mathrm{sgn}(N/A') = \sigma_u\sigma_A$, and
  $a > 0$ along the orbit is assumed here, where the note derives it from
  Lemma 2.1. The times \<open>tx\<close> and \<open>ty\<close> are $\tau_x$ and $\tau_y$. Both types of the
  note are covered at once: type 1 is $\sigma_u\sigma_A = 1$, type 2 is
  $\sigma_u\sigma_A = -1$.
\<close>

theorem chain_inequality:
  fixes su sA :: real
  assumes su: "su = 1 \<or> su = -1" and sA: "sA = 1 \<or> sA = -1"
    and A'sgn: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> 0 < sA * A' z"
    and Nsgn: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> 0 \<le> su * N z"
    and Phi: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> (\<Phi> has_real_derivative 4 * A z / A' z) (at z)"
    and x: "l < x" "x < r" and y: "l < y" "y < r"
    and xy: "0 < su * (y - x)"
    and orb: "orbit_on {t0..T} a b"
    and apos: "\<And>t. t0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> 0 < a t"
    and le: "t0 \<le> T"
    and start: "su * (b t0 - x) \<le> 0"
    and finish: "b T = y"
  obtains tx ty where
    "t0 \<le> tx" "tx < ty" "ty \<le> T" "b tx = x" "b ty = y"
    "\<And>t. tx < t \<Longrightarrow> t < ty \<Longrightarrow> su * x < su * b t \<and> su * b t < su * y"
    "su * sA * (\<Phi> y - \<Phi> x) \<le> su * sA * ((a ty)\<^sup>2 - (a tx)\<^sup>2)"
    "su * sA * (a tx - a_null x) \<le> 0"
    "su * sA * (a ty - a_null y) \<le> 0"
proof -
  define p where "p = (\<lambda>t. su * b t)"
  have db: "(b has_real_derivative 2 * a t * B' (b t) - (a t)\<^sup>2 * A' (b t)) (at t)"
    if "t0 \<le> t" "t \<le> T" for t
    using orb that by (simp add: orbit_on_def)
  have dp: "(p has_real_derivative su * (2 * a t * B' (b t) - (a t)\<^sup>2 * A' (b t))) (at t)"
    if "t0 \<le> t" "t \<le> T" for t
    unfolding p_def by (rule DERIV_cmult[OF db[OF that]])
  have contp: "continuous_on {t0..T} p"
  proof (rule continuous_at_imp_continuous_on, rule ballI)
    fix t assume "t \<in> {t0..T}"
    then have "t0 \<le> t" "t \<le> T" by auto
    from dp[OF this] show "isCont p t" by (rule DERIV_isCont)
  qed
  have lv: "su * x < su * y" using xy by (simp add: algebra_simps)
  have st: "p t0 \<le> su * x" using start by (simp add: p_def algebra_simps)
  have fin: "p T = su * y" using finish by (simp add: p_def)
  obtain tx ty where tt: "t0 \<le> tx" "tx < ty" "ty \<le> T" "p tx = su * x" "p ty = su * y"
    and btw: "\<And>t. tx < t \<Longrightarrow> t < ty \<Longrightarrow> su * x < p t \<and> p t < su * y"
    by (rule first_last_crossing[OF contp lv st fin le]) blast
  have btx: "b tx = x" and bty: "b ty = y"
    using tt(4,5) su by (auto simp: p_def)
  have inI: "l < b t \<and> b t < r" if t: "tx \<le> t" "t \<le> ty" for t
  proof -
    consider "t = tx" | "t = ty" | "tx < t" "t < ty" using t by fastforce
    then show ?thesis
    proof cases
      case 1 then show ?thesis using btx x by simp
    next
      case 2 then show ?thesis using bty y by simp
    next
      case 3
      from btw[OF 3] have "su * x < su * b t" "su * b t < su * y" by (auto simp: p_def)
      then show ?thesis using su x y by auto
    qed
  qed
  have nz: "A' z \<noteq> 0" if "l < z" "z < r" for z
    using A'sgn[OF that] by auto
  have sgn: "0 \<le> su * sA * (N z / A' z)" if z: "l < z" "z < r" for z
  proof -
    have "0 \<le> (su * N z) / (sA * A' z)"
      using Nsgn[OF z] A'sgn[OF z] by (rule divide_nonneg_pos)
    moreover have "su * sA * (N z / A' z) = (su * N z) / (sA * A' z)"
      using sA by auto
    ultimately show ?thesis by simp
  qed
  have mono: "su * sA * ((a tx)\<^sup>2 - \<Phi> (b tx)) \<le> su * sA * ((a ty)\<^sup>2 - \<Phi> (b ty))"
  proof (rule drift_monotone[where l = l and r = r and a = a and b = b
        and ?t1.0 = tx and ?t2.0 = ty and s = "su * sA" and \<Phi> = \<Phi>])
    show "tx \<le> ty" using tt by simp
    show "orbit_on {tx..ty} a b" using orb tt by (auto simp: orbit_on_def)
    show "0 < a t" if "tx \<le> t" "t \<le> ty" for t using apos[of t] that tt by simp
    show "l < b t \<and> b t < r" if "tx \<le> t" "t \<le> ty" for t by (rule inI[OF that])
    show "A' z \<noteq> 0" if "l < z" "z < r" for z by (rule nz[OF that])
    show "0 \<le> su * sA * (N z / A' z)" if "l < z" "z < r" for z by (rule sgn[OF that])
    show "(\<Phi> has_real_derivative 4 * A z / A' z) (at z)" if "l < z" "z < r" for z
      by (rule Phi[OF that])
  qed
  have ineq: "su * sA * (\<Phi> y - \<Phi> x) \<le> su * sA * ((a ty)\<^sup>2 - (a tx)\<^sup>2)"
    using mono by (simp add: btx bty algebra_simps)
  have dty: "0 \<le> su * (2 * a ty * B' y - (a ty)\<^sup>2 * A' y)"
  proof (rule deriv_nonneg_left[where f = p and t = ty and c = tx])
    show "(p has_real_derivative su * (2 * a ty * B' y - (a ty)\<^sup>2 * A' y)) (at ty)"
      using dp[of ty] tt bty by simp
    show "tx < ty" by (rule tt(2))
    show "p s \<le> p ty" if "tx < s" "s < ty" for s using btw[OF that] tt(5) by simp
  qed
  have dtx: "0 \<le> su * (2 * a tx * B' x - (a tx)\<^sup>2 * A' x)"
  proof (rule deriv_nonneg_right[where f = p and t = tx and c = ty])
    show "(p has_real_derivative su * (2 * a tx * B' x - (a tx)\<^sup>2 * A' x)) (at tx)"
      using dp[of tx] tt btx by simp
    show "tx < ty" by (rule tt(2))
    show "p tx \<le> p s" if "tx < s" "s < ty" for s using btw[OF that] tt(4) by simp
  qed
  have nb: "su * sA * (c - a_null z) \<le> 0"
    if z: "l < z" "z < r" and pos: "0 < c"
      and d: "0 \<le> su * (2 * c * B' z - c\<^sup>2 * A' z)" for c z
  proof -
    have Ap: "0 < sA * A' z" by (rule A'sgn[OF z])
    let ?K = "c * (sA * A' z)" and ?X = "su * sA * (c - a_null z)"
    have "su * (2 * c * B' z - c\<^sup>2 * A' z) = - (?K * ?X)"
      using Ap sA by (auto simp: a_null_def field_simps power2_eq_square)
    with d have KX: "?K * ?X \<le> 0" by simp
    have K: "0 < ?K" using pos Ap by simp
    show ?thesis
    proof (rule ccontr)
      assume "\<not> ?X \<le> 0"
      then have "0 < ?X" by simp
      from mult_pos_pos[OF K this] KX show False by simp
    qed
  qed
  show thesis
  proof (rule that[of tx ty])
    show "t0 \<le> tx" "tx < ty" "ty \<le> T" by (rule tt)+
    show "b tx = x" "b ty = y" by (rule btx bty)+
    show "su * x < su * b t \<and> su * b t < su * y" if "tx < t" "t < ty" for t
      using btw[OF that] by (simp add: p_def)
    show "su * sA * (\<Phi> y - \<Phi> x) \<le> su * sA * ((a ty)\<^sup>2 - (a tx)\<^sup>2)" by (rule ineq)
    show "su * sA * (a tx - a_null x) \<le> 0"
      using nb[OF x _ dtx] apos[of tx] tt by simp
    show "su * sA * (a ty - a_null y) \<le> 0"
      using nb[OF y _ dty] apos[of ty] tt by simp
  qed
qed

text \<open>
  The left side of the chain inequality is the work $W(x, y)$ of the note. It is
  positive when $A > 0$.
\<close>

lemma work_positive:
  fixes su sA :: real
  assumes su: "su = 1 \<or> su = -1" and sA: "sA = 1 \<or> sA = -1"
    and A'sgn: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> 0 < sA * A' z"
    and Apos: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> 0 < A z"
    and Phi: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> (\<Phi> has_real_derivative 4 * A z / A' z) (at z)"
    and x: "l < x" "x < r" and y: "l < y" "y < r"
    and xy: "0 < su * (y - x)"
  shows "0 < su * sA * (\<Phi> y - \<Phi> x)"
proof -
  have inc: "sA * \<Phi> u < sA * \<Phi> v" if uv: "l < u" "u < v" "v < r" for u v
  proof (rule DERIV_pos_imp_increasing[where f = "\<lambda>z. sA * \<Phi> z", OF uv(2)])
    fix z assume z: "u \<le> z" "z \<le> v"
    then have zI: "l < z" "z < r" using uv by auto
    have "((\<lambda>z. sA * \<Phi> z) has_real_derivative sA * (4 * A z / A' z)) (at z)"
      by (rule DERIV_cmult[OF Phi[OF zI]])
    moreover have "0 < sA * (4 * A z / A' z)"
    proof -
      have "0 < 4 * A z / (sA * A' z)" using Apos[OF zI] A'sgn[OF zI] by simp
      moreover have "sA * (4 * A z / A' z) = 4 * A z / (sA * A' z)" using sA by auto
      ultimately show ?thesis by simp
    qed
    ultimately show "\<exists>y. ((\<lambda>z. sA * \<Phi> z) has_real_derivative y) (at z) \<and> 0 < y" by blast
  qed
  from su show ?thesis
  proof
    assume s1: "su = 1"
    with xy have "x < y" by simp
    from inc[OF x(1) this y(2)] s1 show ?thesis by (simp add: algebra_simps)
  next
    assume s1: "su = -1"
    with xy have "y < x" by simp
    from inc[OF y(1) this x(2)] s1 show ?thesis by (simp add: algebra_simps)
  qed
qed

end

section \<open>The descent flow\<close>

text \<open>
  Only here are $A'$ and $B'$ the derivatives of $A$ and $B$. The planar field is
  then the descent flow of $L(a, b) = C - 2aB(b) + a^2A(b)$, with $C$ constant.
\<close>

locale descent = planar_field +
  fixes C :: real
  assumes dA: "\<And>z. (A has_real_derivative A' z) (at z)"
    and dB: "\<And>z. (B has_real_derivative B' z) (at z)"
begin

definition L :: "real \<Rightarrow> real \<Rightarrow> real"
  where "L c z = C - 2 * c * B z + c\<^sup>2 * A z"

text \<open>The identity behind Lemma 2.1 of the note: $(L - C)/A = a\,(a - 2a^*(b))$.\<close>

lemma roof_form:
  assumes "A z \<noteq> 0"
  shows "L c z - C = A z * (c * (c - 2 * a_star z))"
  using assms by (simp add: L_def a_star_def field_simps power2_eq_square)

text \<open>$L$ decreases along orbits by the squared speeds: $\dot L = -\dot a^2 - \dot b^2$.\<close>

proposition dissipation:
  assumes orb: "orbit_on S a b" and t: "t \<in> S"
  shows "((\<lambda>s. L (a s) (b s)) has_real_derivative
          - (2 * B (b t) - 2 * a t * A (b t))\<^sup>2
          - (2 * a t * B' (b t) - (a t)\<^sup>2 * A' (b t))\<^sup>2) (at t)"
proof -
  let ?da = "2 * B (b t) - 2 * a t * A (b t)"
  let ?db = "2 * a t * B' (b t) - (a t)\<^sup>2 * A' (b t)"
  from orb t have da: "(a has_real_derivative ?da) (at t)"
    and db: "(b has_real_derivative ?db) (at t)"
    by (auto simp: orbit_on_def)
  have dAb: "((\<lambda>s. A (b s)) has_real_derivative A' (b t) * ?db) (at t)"
    by (rule DERIV_chain2[OF dA db])
  have dBb: "((\<lambda>s. B (b s)) has_real_derivative B' (b t) * ?db) (at t)"
    by (rule DERIV_chain2[OF dB db])
  have d2a: "((\<lambda>s. 2 * a s) has_real_derivative 2 * ?da) (at t)"
    by (rule DERIV_cmult[OF da])
  have dsq: "((\<lambda>s. (a s)\<^sup>2) has_real_derivative 2 * a t * ?da) (at t)"
    using DERIV_power[OF da, of 2] by (simp add: mult_ac)
  have e1: "((\<lambda>s. 2 * a s * B (b s)) has_real_derivative
      2 * ?da * B (b t) + B' (b t) * ?db * (2 * a t)) (at t)"
    by (rule DERIV_mult[OF d2a dBb])
  have e2: "((\<lambda>s. (a s)\<^sup>2 * A (b s)) has_real_derivative
      2 * a t * ?da * A (b t) + A' (b t) * ?db * (a t)\<^sup>2) (at t)"
    by (rule DERIV_mult[OF dsq dAb])
  have "((\<lambda>s. C - 2 * a s * B (b s) + (a s)\<^sup>2 * A (b s)) has_real_derivative
      0 - (2 * ?da * B (b t) + B' (b t) * ?db * (2 * a t))
        + (2 * a t * ?da * A (b t) + A' (b t) * ?db * (a t)\<^sup>2)) (at t)"
    by (rule DERIV_add[OF DERIV_diff[OF DERIV_const e1] e2])
  moreover have "0 - (2 * ?da * B (b t) + B' (b t) * ?db * (2 * a t))
        + (2 * a t * ?da * A (b t) + A' (b t) * ?db * (a t)\<^sup>2) = - ?da\<^sup>2 - ?db\<^sup>2"
    by (simp add: power2_eq_square algebra_simps)
  ultimately show ?thesis by (simp add: L_def)
qed

text \<open>
  Lemma 2.1 of the note, as an invariance statement. An orbit that starts below
  the roof $L = C$ with $a > 0$ stays below it, keeps $a > 0$, and stays over
  $\{B > 0\}$ between the line $a = 0$ and the curve $a = 2a^*(b)$.
\<close>

lemma below_roof:
  assumes orb: "orbit_on {t0..T} a b"
    and Apos: "\<And>z. 0 < A z"
    and start: "L (a t0) (b t0) < C" and a0: "0 < a t0"
    and t: "t0 \<le> t" "t \<le> T"
  shows "L (a t) (b t) < C" and "0 < a t" and "0 < B (b t)" and "a t < 2 * a_star (b t)"
proof -
  have below: "L (a s) (b s) < C" if s: "t0 \<le> s" "s \<le> T" for s
  proof -
    have "- L (a t0) (b t0) \<le> - L (a s) (b s)"
    proof (rule DERIV_nonneg_imp_nondecreasing[where f = "\<lambda>r. - L (a r) (b r)", OF s(1)])
      fix r assume r: "t0 \<le> r" "r \<le> s"
      then have rS: "r \<in> {t0..T}" using s by simp
      let ?D = "- (2 * B (b r) - 2 * a r * A (b r))\<^sup>2
          - (2 * a r * B' (b r) - (a r)\<^sup>2 * A' (b r))\<^sup>2"
      have "((\<lambda>r. - L (a r) (b r)) has_real_derivative - ?D) (at r)"
        by (rule DERIV_minus[OF dissipation[OF orb rS]])
      moreover have "0 \<le> - ?D" by simp
      ultimately show "\<exists>y. ((\<lambda>r. - L (a r) (b r)) has_real_derivative y) (at r) \<and> 0 \<le> y"
        by blast
    qed
    with start show ?thesis by simp
  qed
  have nz: "a s \<noteq> 0" if s: "t0 \<le> s" "s \<le> T" for s
  proof
    assume "a s = 0"
    then have "L (a s) (b s) = C" by (simp add: L_def)
    with below[OF s] show False by simp
  qed
  have conta: "continuous_on {t0..t} a"
  proof (rule continuous_at_imp_continuous_on, rule ballI)
    fix s assume "s \<in> {t0..t}"
    then have "s \<in> {t0..T}" using t by simp
    with orb have "(a has_real_derivative 2 * B (b s) - 2 * a s * A (b s)) (at s)"
      by (simp add: orbit_on_def)
    then show "isCont a s" by (rule DERIV_isCont)
  qed
  show apos: "0 < a t"
  proof (rule ccontr)
    assume "\<not> 0 < a t"
    then have "a t \<le> 0" by simp
    then obtain s where "t0 \<le> s" "s \<le> t" "a s = 0"
      using IVT2'[of a t 0 t0] a0 t(1) conta by auto
    with nz[of s] t show False by simp
  qed
  show "L (a t) (b t) < C" by (rule below[OF t])
  have "A (b t) * (a t * (a t - 2 * a_star (b t))) < 0"
    using below[OF t] roof_form[of "b t" "a t"] Apos[of "b t"] by simp
  then have "a t * (a t - 2 * a_star (b t)) < 0"
    using Apos[of "b t"] by (simp add: mult_less_0_iff)
  then show lt: "a t < 2 * a_star (b t)"
    using apos by (simp add: mult_less_0_iff)
  with apos have "0 < a_star (b t)" by simp
  then show "0 < B (b t)"
    using Apos[of "b t"] by (simp add: a_star_def zero_less_divide_iff)
qed

text \<open>
  Proposition 9.2 for an orbit below the roof: the hypothesis $a > 0$ along the
  orbit is replaced by $L < C$ and $a > 0$ at the starting time.
\<close>

theorem chain_inequality_below_roof:
  fixes su sA :: real
  assumes su: "su = 1 \<or> su = -1" and sA: "sA = 1 \<or> sA = -1"
    and Apos: "\<And>z. 0 < A z"
    and A'sgn: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> 0 < sA * A' z"
    and Nsgn: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> 0 \<le> su * N z"
    and Phi: "\<And>z. l < z \<Longrightarrow> z < r \<Longrightarrow> (\<Phi> has_real_derivative 4 * A z / A' z) (at z)"
    and x: "l < x" "x < r" and y: "l < y" "y < r"
    and xy: "0 < su * (y - x)"
    and orb: "orbit_on {t0..T} a b"
    and roof: "L (a t0) (b t0) < C" and a0: "0 < a t0"
    and le: "t0 \<le> T"
    and start: "su * (b t0 - x) \<le> 0"
    and finish: "b T = y"
  obtains tx ty where
    "t0 \<le> tx" "tx < ty" "ty \<le> T" "b tx = x" "b ty = y"
    "\<And>t. tx < t \<Longrightarrow> t < ty \<Longrightarrow> su * x < su * b t \<and> su * b t < su * y"
    "su * sA * (\<Phi> y - \<Phi> x) \<le> su * sA * ((a ty)\<^sup>2 - (a tx)\<^sup>2)"
    "su * sA * (a tx - a_null x) \<le> 0"
    "su * sA * (a ty - a_null y) \<le> 0"
proof -
  have apos: "0 < a t" if "t0 \<le> t" "t \<le> T" for t
    by (rule below_roof(2)[OF orb Apos roof a0 that])
  show thesis
  proof (rule chain_inequality[OF su sA A'sgn Nsgn Phi x y xy orb apos le start finish])
    fix tx ty
    assume h: "t0 \<le> tx" "tx < ty" "ty \<le> T" "b tx = x" "b ty = y"
      "\<And>t. tx < t \<Longrightarrow> t < ty \<Longrightarrow> su * x < su * b t \<and> su * b t < su * y"
      "su * sA * (\<Phi> y - \<Phi> x) \<le> su * sA * ((a ty)\<^sup>2 - (a tx)\<^sup>2)"
      "su * sA * (a tx - a_null x) \<le> 0"
      "su * sA * (a ty - a_null y) \<le> 0"
    show thesis by (rule that[OF h])
  qed
qed

end

end
