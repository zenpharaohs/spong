(*  Title:      Launch.thy
    The launch from a saddle: every orbit that leaves it lies in a cone and
    leaves a block around it through one named edge.
*)

theory Launch
  imports Fence
begin

text \<open>
  A saddle of the loss has two unstable branches, and a certified portrait has
  to say where each of them goes. The fences of \<open>Fence\<close> carry an orbit
  from one window to the next; this theory supplies the first window.

  Write $F = -\nabla L$ for the field and $H$ for the Hessian of $L$. Along an
  orbit $\dot F = -HF$. Take a vector $s$, its quarter turn $u$, and
  $x = s\cdot F$, $y = u\cdot F$, $Q = x^2 - k\,y^2$. Then $Q$ vanishes at
  every critical point, wherever it is, and
  \[ |s|^2\,\dot Q = -\bigl(2g_{ss}x^2 + 2(1-k)g_{su}xy - 2k\,g_{uu}y^2\bigr), \]
  with $g$ the Hessian in the basis $(s,u)$. If the form on the right is at
  least $c\,(x^2+y^2)$ on a block $K$ around the saddle, then $Q$ decreases
  along every orbit in $K$. An orbit that comes out of the saddle has
  $Q\to 0$ backward in time, hence $Q<0$ for as long as it stays in $K$: it
  lies in the cone $x^2 < k\,y^2$. There $y$ keeps one sign, the orbit leaves
  $K$ in finite time, and it cannot leave through an edge on which
  $Q\ge 0$. So it leaves through the edge on which $y$ has its sign.

  Nothing here uses the coordinates of the saddle, which are algebraic numbers.
  The hypotheses are inequalities between polynomials on $K$ and on its edges,
  which exact rational arithmetic decides (\<open>scripts/launch_block.py\<close>).
\<close>

section \<open>Three small lemmas\<close>

text \<open>The test for a positive semidefinite binary form.\<close>

lemma pd2:
  fixes p q r x y :: real
  assumes p: "0 < p" and det: "q\<^sup>2 \<le> p * r"
  shows "0 \<le> p * x\<^sup>2 + 2 * q * x * y + r * y\<^sup>2"
proof -
  have "p * (p * x\<^sup>2 + 2 * q * x * y + r * y\<^sup>2) = (p * x + q * y)\<^sup>2 + (p * r - q\<^sup>2) * y\<^sup>2"
    by (simp add: power2_eq_square algebra_simps)
  moreover have "0 \<le> (p * x + q * y)\<^sup>2 + (p * r - q\<^sup>2) * y\<^sup>2"
    using det by (intro add_nonneg_nonneg mult_nonneg_nonneg) auto
  ultimately have "0 \<le> p * (p * x\<^sup>2 + 2 * q * x * y + r * y\<^sup>2)" by simp
  then show ?thesis using p by (simp add: zero_le_mult_iff)
qed

text \<open>A continuous quantity that is $\le 0$ before a time is $\le 0$ at it.\<close>

lemma closed_left:
  fixes h :: "real \<Rightarrow> real"
  assumes c: "isCont h t" and le: "\<And>s. s < t \<Longrightarrow> h s \<le> 0"
  shows "h t \<le> 0"
proof (rule ccontr)
  assume "\<not> h t \<le> 0"
  then have pos: "0 < h t" by simp
  from c have "h \<midarrow>t\<rightarrow> h t" by (simp add: isCont_def)
  from LIM_D[OF this pos] obtain d where d: "0 < d"
    and near: "\<forall>x. x \<noteq> t \<and> norm (x - t) < d \<longrightarrow> norm (h x - h t) < h t" by blast
  have "norm (h (t - d / 2) - h t) < h t" using d near by auto
  then have "\<bar>h (t - d / 2) - h t\<bar> < h t" by (simp add: real_norm_def)
  then have "0 < h (t - d / 2)" by linarith
  moreover have "h (t - d / 2) \<le> 0" using d by (intro le) simp
  ultimately show False by simp
qed

text \<open>A continuous quantity that is negative at a time is negative near it.\<close>

lemma neg_nearby:
  fixes h :: "real \<Rightarrow> real"
  assumes c: "isCont h t" and neg: "h t < 0"
  shows "\<exists>d>0. \<forall>s. \<bar>s - t\<bar> < d \<longrightarrow> h s < 0"
proof -
  from c have lim: "h \<midarrow>t\<rightarrow> h t" by (simp add: isCont_def)
  have pos: "0 < - h t" using neg by simp
  from LIM_D[OF lim pos] obtain d where d: "0 < d"
    and near: "\<forall>x. x \<noteq> t \<and> norm (x - t) < d \<longrightarrow> norm (h x - h t) < - h t" by blast
  have "h s < 0" if s: "\<bar>s - t\<bar> < d" for s
  proof (cases "s = t")
    case True
    then show ?thesis using neg by simp
  next
    case False
    with near s have "norm (h s - h t) < - h t" by (simp add: real_norm_def)
    then have "\<bar>h s - h t\<bar> < - h t" by (simp add: real_norm_def)
    then show ?thesis by linarith
  qed
  with d show ?thesis by blast
qed

section \<open>Leaving a block: the argument in time alone\<close>

text \<open>
  Here \<open>inK t\<close> says that the orbit is in the block at time \<open>t\<close>, \<open>Q\<close> and
  \<open>U\<close> are the cone function and the exit coordinate along the orbit, and
  \<open>\<phi>\<close> is the squared speed. The orbit is in the block up to a time
  \<open>\<tau>\<close> and not beyond; until then \<open>Q < 0\<close> and \<open>U\<close> keeps one sign.
\<close>

lemma cone_exit:
  fixes Q U \<phi> :: "real \<Rightarrow> real" and inK :: "real \<Rightarrow> bool"
  assumes early: "\<And>t. t \<le> T0 \<Longrightarrow> inK t"
    and shut: "\<And>t. (\<And>s. s < t \<Longrightarrow> inK s) \<Longrightarrow> inK t"
    and dQ: "\<And>t. inK t \<Longrightarrow> \<exists>y. (Q has_real_derivative y) (at t) \<and> y \<le> - c * \<phi> t"
    and pos: "\<And>t. 0 < \<phi> t"
    and lim: "(Q \<longlongrightarrow> 0) at_bot"
    and dom: "\<And>t. - Q t \<le> \<mu> * \<phi> t"
    and bdd: "\<And>t. inK t \<Longrightarrow> \<phi> t \<le> \<Phi>"
    and c: "0 < c" and \<mu>: "0 < \<mu>"
    and cone: "\<And>t. Q t < 0 \<Longrightarrow> U t \<noteq> 0"
    and contU: "\<And>t. isCont U t"
  obtains \<tau> where "T0 \<le> \<tau>"
    and "\<And>t. t \<le> \<tau> \<Longrightarrow> inK t"
    and "\<And>t. t \<le> \<tau> \<Longrightarrow> Q t < 0"
    and "(\<forall>t\<le>\<tau>. 0 < U t) \<or> (\<forall>t\<le>\<tau>. U t < 0)"
    and "\<And>\<epsilon>. 0 < \<epsilon> \<Longrightarrow> \<exists>t. \<tau> < t \<and> t < \<tau> + \<epsilon> \<and> \<not> inK t"
proof -
  define J where "J = {t. \<forall>s\<le>t. inK s}"
  have T0J: "T0 \<in> J" using early by (simp add: J_def)
  have down: "s \<in> J" if "t \<in> J" "s \<le> t" for s t using that by (auto simp: J_def)
  have slope: "\<exists>y. (Q has_real_derivative y) (at s) \<and> y < 0" if "inK s" for s
  proof -
    from dQ[OF that] obtain y where y: "(Q has_real_derivative y) (at s)" "y \<le> - c * \<phi> s"
      by blast
    have "0 < c * \<phi> s" using c pos by (rule mult_pos_pos)
    with y show ?thesis by (intro exI[of _ y]) simp
  qed
  have neg: "Q t < 0" if "t \<in> J" for t
  proof (rule decreasing_from_zero[OF _ lim order_refl])
    fix s assume "s \<le> t"
    with that have "inK s" by (simp add: J_def)
    then show "\<exists>y. (Q has_real_derivative y) (at s) \<and> y < 0" by (rule slope)
  qed
  define q0 where "q0 = - Q T0"
  have q0: "0 < q0" using neg[OF T0J] by (simp add: q0_def)
  define m where "m = c * q0 / \<mu>"
  have m: "0 < m" using c q0 \<mu> by (simp add: m_def)
  have bound: "t \<le> T0 + (\<mu> * \<Phi> - q0) / m" if tJ: "t \<in> J" and le: "T0 \<le> t" for t
  proof -
    have inK: "inK s" if "s \<le> t" for s using tJ that by (simp add: J_def)
    have below: "Q s \<le> Q T0" if s: "T0 \<le> s" "s \<le> t" for s
    proof (rule DERIV_nonpos_imp_nonincreasing[OF s(1)])
      fix r assume r: "T0 \<le> r" "r \<le> s"
      then have "inK r" using s by (intro inK) simp
      from slope[OF this] show "\<exists>y. (Q has_real_derivative y) (at r) \<and> y \<le> 0"
        by (auto intro: less_imp_le)
    qed
    have "t - T0 \<le> (\<mu> * \<Phi> - (- Q T0)) / m"
    proof (rule dwell_bound[where \<psi> = "\<lambda>s. - Q s", OF le m])
      fix s assume s: "T0 \<le> s" "s \<le> t"
      from dQ[OF inK[OF s(2)]] obtain y
        where y: "(Q has_real_derivative y) (at s)" "y \<le> - c * \<phi> s" by blast
      have "q0 \<le> - Q s" using below[OF s] by (simp add: q0_def)
      also have "\<dots> \<le> \<mu> * \<phi> s" by (rule dom)
      finally have "q0 / \<mu> \<le> \<phi> s" using \<mu> by (simp add: field_simps)
      then have "c * (q0 / \<mu>) \<le> c * \<phi> s" using c by (intro mult_left_mono) auto
      then have "m \<le> - y" using y(2) by (simp add: m_def)
      moreover have "((\<lambda>s. - Q s) has_real_derivative - y) (at s)"
        by (rule DERIV_minus[OF y(1)])
      ultimately show "\<exists>z. ((\<lambda>s. - Q s) has_real_derivative z) (at s) \<and> m \<le> z" by blast
    next
      have "- Q t \<le> \<mu> * \<phi> t" by (rule dom)
      also have "\<dots> \<le> \<mu> * \<Phi>"
        using bdd[OF inK[OF order_refl]] \<mu> by (intro mult_left_mono) auto
      finally show "- Q t \<le> \<mu> * \<Phi>" .
    qed
    then show ?thesis by (simp add: q0_def)
  qed
  have bddJ: "bdd_above J"
  proof (rule bdd_aboveI[of _ "max T0 (T0 + (\<mu> * \<Phi> - q0) / m)"])
    fix t assume "t \<in> J"
    then show "t \<le> max T0 (T0 + (\<mu> * \<Phi> - q0) / m)"
      using bound[of t] by (cases "T0 \<le> t") auto
  qed
  have ne: "J \<noteq> {}" using T0J by blast
  define \<tau> where "\<tau> = Sup J"
  have before: "inK s" if "s < \<tau>" for s
  proof -
    from that obtain t where "t \<in> J" "s < t"
      unfolding \<tau>_def using less_cSup_iff[OF ne bddJ] by blast
    then show ?thesis by (auto simp: J_def)
  qed
  have at\<tau>: "inK \<tau>" by (rule shut) (rule before)
  have \<tau>J: "\<tau> \<in> J"
    unfolding J_def
  proof (intro CollectI allI impI)
    fix s assume "s \<le> \<tau>"
    then show "inK s" using before[of s] at\<tau> by (cases "s = \<tau>") auto
  qed
  have T0\<tau>: "T0 \<le> \<tau>" unfolding \<tau>_def by (rule cSup_upper[OF T0J bddJ])
  have leave: "\<exists>t. \<tau> < t \<and> t < \<tau> + \<epsilon> \<and> \<not> inK t" if \<epsilon>: "0 < \<epsilon>" for \<epsilon>
  proof -
    have "\<tau> + \<epsilon> / 2 \<notin> J"
    proof
      assume "\<tau> + \<epsilon> / 2 \<in> J"
      then have "\<tau> + \<epsilon> / 2 \<le> \<tau>" unfolding \<tau>_def by (rule cSup_upper[OF _ bddJ])
      with \<epsilon> show False by simp
    qed
    then obtain s where s: "s \<le> \<tau> + \<epsilon> / 2" "\<not> inK s" by (auto simp: J_def)
    have "\<tau> < s"
    proof (rule ccontr)
      assume "\<not> \<tau> < s"
      then have "s \<le> \<tau>" by simp
      with \<tau>J have "inK s" by (simp add: J_def)
      with s(2) show False by simp
    qed
    with s \<epsilon> show ?thesis by (intro exI[of _ s]) auto
  qed
  have negQ: "Q t < 0" if "t \<le> \<tau>" for t by (rule neg[OF down[OF \<tau>J that]])
  have sign: "(\<forall>t\<le>\<tau>. 0 < U t) \<or> (\<forall>t\<le>\<tau>. U t < 0)"
  proof (rule ccontr)
    assume "\<not> ((\<forall>t\<le>\<tau>. 0 < U t) \<or> (\<forall>t\<le>\<tau>. U t < 0))"
    then obtain t1 t2 where t1: "t1 \<le> \<tau>" "\<not> 0 < U t1" and t2: "t2 \<le> \<tau>" "\<not> U t2 < 0"
      by blast
    have n1: "U t1 < 0" using cone[OF negQ[OF t1(1)]] t1(2) by simp
    have n2: "0 < U t2" using cone[OF negQ[OF t2(1)]] t2(2) by simp
    have cont: "continuous_on S U" for S :: "real set"
      by (rule continuous_at_imp_continuous_on) (simp add: contU)
    have "\<exists>x. x \<le> \<tau> \<and> U x = 0"
    proof (cases "t1 \<le> t2")
      case True
      have "continuous_on {t1..t2} U" by (rule cont)
      from IVT'[of U t1 0 t2, OF less_imp_le[OF n1] less_imp_le[OF n2] True this]
      obtain x where "t1 \<le> x" "x \<le> t2" "U x = 0" by blast
      then show ?thesis using t2(1) by (intro exI[of _ x]) simp
    next
      case False
      then have le: "t2 \<le> t1" by simp
      have "continuous_on {t2..t1} U" by (rule cont)
      from IVT2'[of U t1 0 t2, OF less_imp_le[OF n1] less_imp_le[OF n2] le this]
      obtain x where "t2 \<le> x" "x \<le> t1" "U x = 0" by blast
      then show ?thesis using t1(1) by (intro exI[of _ x]) simp
    qed
    then obtain x where x: "x \<le> \<tau>" "U x = 0" by blast
    from cone[OF negQ[OF x(1)]] x(2) show False by simp
  qed
  show ?thesis
  proof (rule that[of \<tau>])
    show "T0 \<le> \<tau>" by (rule T0\<tau>)
    show "inK t" if "t \<le> \<tau>" for t using \<tau>J that by (simp add: J_def)
    show "Q t < 0" if "t \<le> \<tau>" for t by (rule negQ[OF that])
    show "(\<forall>t\<le>\<tau>. 0 < U t) \<or> (\<forall>t\<le>\<tau>. U t < 0)" by (rule sign)
    show "\<exists>t. \<tau> < t \<and> t < \<tau> + \<epsilon> \<and> \<not> inK t" if "0 < \<epsilon>" for \<epsilon> by (rule leave[OF that])
  qed
qed

section \<open>The cone of the descent flow\<close>

text \<open>Two identities of plain algebra, kept apart from the calculus.\<close>

lemma quarter_turn_norm:
  fixes s1 s2 u v :: real
  shows "(s1 * u + s2 * v)\<^sup>2 + (s1 * v - s2 * u)\<^sup>2 = (s1\<^sup>2 + s2\<^sup>2) * (u\<^sup>2 + v\<^sup>2)"
  by (simp add: power2_eq_square algebra_simps)

text \<open>
  With $x = s\cdot F$, $y = u\cdot F$ and $\dot F = -HF$, the rate of
  $x^2 - k\,y^2$ in the basis $(s,u)$.
\<close>

lemma cone_algebra:
  fixes s1 s2 k u v h11 h12 h22 :: real
  shows "(s1\<^sup>2 + s2\<^sup>2) *
      (2 * (s1 * u + s2 * v) * (s1 * (- (h11 * u + h12 * v)) + s2 * (- (h12 * u + h22 * v)))
       - k * (2 * (s1 * v - s2 * u) * (s1 * (- (h12 * u + h22 * v)) - s2 * (- (h11 * u + h12 * v)))))
    = - (2 * (s1\<^sup>2 * h11 + 2 * s1 * s2 * h12 + s2\<^sup>2 * h22) * (s1 * u + s2 * v)\<^sup>2
         + 2 * ((1 - k) * (s1 * s2 * (h22 - h11) + (s1\<^sup>2 - s2\<^sup>2) * h12))
             * (s1 * u + s2 * v) * (s1 * v - s2 * u)
         + (- 2 * k * (s2\<^sup>2 * h11 - 2 * s1 * s2 * h12 + s1\<^sup>2 * h22)) * (s1 * v - s2 * u)\<^sup>2)"
  by (simp add: power2_eq_square algebra_simps)

lemma DERIV_sq:
  fixes f :: "real \<Rightarrow> real"
  assumes "(f has_real_derivative D) (at t)"
  shows "((\<lambda>s. (f s)\<^sup>2) has_real_derivative 2 * f t * D) (at t)"
  using DERIV_power[OF assms, of 2] by (simp add: mult_ac)

text \<open>
  The second derivatives of $A$ and $B$ enter through the Hessian of $L$:
  $H_{11} = 2A$, $H_{12} = 2aA' - 2B'$, $H_{22} = a^2A'' - 2aB''$.
\<close>

locale descent2 = descent +
  fixes A'' B'' :: "real \<Rightarrow> real"
  assumes dA': "\<And>z. (A' has_real_derivative A'' z) (at z)"
    and dB': "\<And>z. (B' has_real_derivative B'' z) (at z)"
begin

definition fa :: "real \<Rightarrow> real \<Rightarrow> real"
  where "fa p q = 2 * B q - 2 * p * A q"

definition fb :: "real \<Rightarrow> real \<Rightarrow> real"
  where "fb p q = 2 * p * B' q - p\<^sup>2 * A' q"

definition H11 :: "real \<Rightarrow> real \<Rightarrow> real"
  where "H11 p q = 2 * A q"

definition H12 :: "real \<Rightarrow> real \<Rightarrow> real"
  where "H12 p q = 2 * p * A' q - 2 * B' q"

definition H22 :: "real \<Rightarrow> real \<Rightarrow> real"
  where "H22 p q = p\<^sup>2 * A'' q - 2 * p * B'' q"

text \<open>Along an orbit the velocity obeys $\dot F = -HF$.\<close>

lemma velocity_deriv:
  assumes orb: "orbit_on S a b" and t: "t \<in> S"
  shows "((\<lambda>s. fa (a s) (b s)) has_real_derivative
          - (H11 (a t) (b t) * fa (a t) (b t) + H12 (a t) (b t) * fb (a t) (b t))) (at t)"
    and "((\<lambda>s. fb (a s) (b s)) has_real_derivative
          - (H12 (a t) (b t) * fa (a t) (b t) + H22 (a t) (b t) * fb (a t) (b t))) (at t)"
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
  have dA'b: "((\<lambda>s. A' (b s)) has_real_derivative A'' (b t) * ?db) (at t)"
    by (rule DERIV_chain2[OF dA' db])
  have dB'b: "((\<lambda>s. B' (b s)) has_real_derivative B'' (b t) * ?db) (at t)"
    by (rule DERIV_chain2[OF dB' db])
  have d2a: "((\<lambda>s. 2 * a s) has_real_derivative 2 * ?da) (at t)"
    by (rule DERIV_cmult[OF da])
  have dsq: "((\<lambda>s. (a s)\<^sup>2) has_real_derivative 2 * a t * ?da) (at t)"
    by (rule DERIV_sq[OF da])
  have e1: "((\<lambda>s. 2 * B (b s)) has_real_derivative 2 * (B' (b t) * ?db)) (at t)"
    by (rule DERIV_cmult[OF dBb])
  have e2: "((\<lambda>s. 2 * a s * A (b s)) has_real_derivative
      2 * ?da * A (b t) + A' (b t) * ?db * (2 * a t)) (at t)"
    by (rule DERIV_mult[OF d2a dAb])
  have D1: "((\<lambda>s. 2 * B (b s) - 2 * a s * A (b s)) has_real_derivative
      2 * (B' (b t) * ?db) - (2 * ?da * A (b t) + A' (b t) * ?db * (2 * a t))) (at t)"
    by (rule DERIV_diff[OF e1 e2])
  have E1: "2 * (B' (b t) * y) - (2 * x * A (b t) + A' (b t) * y * (2 * a t))
      = - (2 * A (b t) * x + (2 * a t * A' (b t) - 2 * B' (b t)) * y)" for x y :: real
    by (simp add: algebra_simps)
  from D1 show "((\<lambda>s. fa (a s) (b s)) has_real_derivative
          - (H11 (a t) (b t) * fa (a t) (b t) + H12 (a t) (b t) * fb (a t) (b t))) (at t)"
    unfolding fa_def fb_def H11_def H12_def E1 .
  have e3: "((\<lambda>s. 2 * a s * B' (b s)) has_real_derivative
      2 * ?da * B' (b t) + B'' (b t) * ?db * (2 * a t)) (at t)"
    by (rule DERIV_mult[OF d2a dB'b])
  have e4: "((\<lambda>s. (a s)\<^sup>2 * A' (b s)) has_real_derivative
      2 * a t * ?da * A' (b t) + A'' (b t) * ?db * (a t)\<^sup>2) (at t)"
    by (rule DERIV_mult[OF dsq dA'b])
  have D2: "((\<lambda>s. 2 * a s * B' (b s) - (a s)\<^sup>2 * A' (b s)) has_real_derivative
      2 * ?da * B' (b t) + B'' (b t) * ?db * (2 * a t)
        - (2 * a t * ?da * A' (b t) + A'' (b t) * ?db * (a t)\<^sup>2)) (at t)"
    by (rule DERIV_diff[OF e3 e4])
  have E2: "2 * x * B' (b t) + B'' (b t) * y * (2 * a t)
        - (2 * a t * x * A' (b t) + A'' (b t) * y * (a t)\<^sup>2)
      = - ((2 * a t * A' (b t) - 2 * B' (b t)) * x
           + ((a t)\<^sup>2 * A'' (b t) - 2 * a t * B'' (b t)) * y)" for x y :: real
    by (simp add: algebra_simps)
  from D2 show "((\<lambda>s. fb (a s) (b s)) has_real_derivative
          - (H12 (a t) (b t) * fa (a t) (b t) + H22 (a t) (b t) * fb (a t) (b t))) (at t)"
    unfolding fa_def fb_def H12_def H22_def E2 .
qed

end

section \<open>The launch block\<close>

text \<open>
  The block is $K = \{h_1\le 0,\ h_2\le 0,\ h_3\le 0,\ h_4\le 0\}$: \<open>h1\<close> and
  \<open>h3\<close> are the two exit edges, \<open>h2\<close> and \<open>h4\<close> the two sides. The edges
  need not be straight; they need only be continuous along the orbit, which
  \<open>straight_edge\<close> supplies for a straight one.

  The orbit is any orbit that is not a critical point, whose speed tends to
  $0$ backward in time, and which lies in $K$ up to some time: that is every
  orbit other than the saddle itself with the saddle as its limit at $-\infty$.
  The conclusion names the time \<open>\<tau>\<close> at which it leaves $K$, and the edge:
  \<open>h1\<close> if $y > 0$ along it, \<open>h3\<close> if $y < 0$.
\<close>

lemma (in planar_field) straight_edge:
  assumes orb: "orbit_on UNIV a b"
  shows "isCont (\<lambda>r. \<alpha> * a r + \<beta> * b r + \<gamma>) t"
proof -
  from orb have "(a has_real_derivative 2 * B (b t) - 2 * a t * A (b t)) (at t)"
    and "(b has_real_derivative 2 * a t * B' (b t) - (a t)\<^sup>2 * A' (b t)) (at t)"
    by (auto simp: orbit_on_def)
  then have "isCont a t" "isCont b t" by (auto intro: DERIV_isCont)
  then show ?thesis by (auto intro!: continuous_intros)
qed

context descent2
begin

theorem launch_block:
  fixes s1 s2 k c \<Phi> T0 :: real
    and h1 h2 h3 h4 :: "real \<Rightarrow> real \<Rightarrow> real"
    and a b :: "real \<Rightarrow> real"
  defines "X \<equiv> \<lambda>p q. s1 * fa p q + s2 * fb p q"
    and "Y \<equiv> \<lambda>p q. s1 * fb p q - s2 * fa p q"
    and "gss \<equiv> \<lambda>p q. s1\<^sup>2 * H11 p q + 2 * s1 * s2 * H12 p q + s2\<^sup>2 * H22 p q"
    and "gsu \<equiv> \<lambda>p q. s1 * s2 * (H22 p q - H11 p q) + (s1\<^sup>2 - s2\<^sup>2) * H12 p q"
    and "guu \<equiv> \<lambda>p q. s2\<^sup>2 * H11 p q - 2 * s1 * s2 * H12 p q + s1\<^sup>2 * H22 p q"
    and "K \<equiv> \<lambda>p q. h1 p q \<le> 0 \<and> h2 p q \<le> 0 \<and> h3 p q \<le> 0 \<and> h4 p q \<le> 0"
  assumes orb: "orbit_on UNIV a b"
    and sv: "s1 \<noteq> 0 \<or> s2 \<noteq> 0" and kpos: "0 < k" and cpos: "0 < c"
    and moving: "\<And>t. fa (a t) (b t) \<noteq> 0 \<or> fb (a t) (b t) \<noteq> 0"
    and lim_a: "((\<lambda>t. fa (a t) (b t)) \<longlongrightarrow> 0) at_bot"
    and lim_b: "((\<lambda>t. fb (a t) (b t)) \<longlongrightarrow> 0) at_bot"
    and early: "\<And>t. t \<le> T0 \<Longrightarrow> K (a t) (b t)"
    and c1: "\<And>t. isCont (\<lambda>r. h1 (a r) (b r)) t"
    and c2: "\<And>t. isCont (\<lambda>r. h2 (a r) (b r)) t"
    and c3: "\<And>t. isCont (\<lambda>r. h3 (a r) (b r)) t"
    and c4: "\<And>t. isCont (\<lambda>r. h4 (a r) (b r)) t"
    and C2: "\<And>p q. K p q \<Longrightarrow> c < 2 * gss p q \<and>
        ((1 - k) * gsu p q)\<^sup>2 \<le> (2 * gss p q - c) * (- 2 * k * guu p q - c)"
    and C5: "\<And>p q. K p q \<Longrightarrow> (fa p q)\<^sup>2 + (fb p q)\<^sup>2 \<le> \<Phi>"
    and side2: "\<And>p q. K p q \<Longrightarrow> h2 p q = 0 \<Longrightarrow> k * (Y p q)\<^sup>2 \<le> (X p q)\<^sup>2"
    and side4: "\<And>p q. K p q \<Longrightarrow> h4 p q = 0 \<Longrightarrow> k * (Y p q)\<^sup>2 \<le> (X p q)\<^sup>2"
    and exit1: "\<And>p q. K p q \<Longrightarrow> h1 p q = 0 \<Longrightarrow> 0 < Y p q"
    and exit3: "\<And>p q. K p q \<Longrightarrow> h3 p q = 0 \<Longrightarrow> Y p q < 0"
  obtains \<tau> where "T0 \<le> \<tau>"
    and "\<And>t. t \<le> \<tau> \<Longrightarrow> K (a t) (b t)"
    and "\<And>t. t \<le> \<tau> \<Longrightarrow> (X (a t) (b t))\<^sup>2 < k * (Y (a t) (b t))\<^sup>2"
    and "(h1 (a \<tau>) (b \<tau>) = 0 \<and> (\<forall>t\<le>\<tau>. 0 < Y (a t) (b t)))
       \<or> (h3 (a \<tau>) (b \<tau>) = 0 \<and> (\<forall>t\<le>\<tau>. Y (a t) (b t) < 0))"
    and "\<And>\<epsilon>. 0 < \<epsilon> \<Longrightarrow> \<exists>t. \<tau> < t \<and> t < \<tau> + \<epsilon> \<and> \<not> K (a t) (b t)"
proof -
  define n2 where "n2 = s1\<^sup>2 + s2\<^sup>2"
  have n2: "0 < n2" using sv by (simp add: n2_def sum_power2_gt_zero_iff)
  let ?X = "\<lambda>t. X (a t) (b t)"
  let ?Y = "\<lambda>t. Y (a t) (b t)"
  let ?Q = "\<lambda>t. (?X t)\<^sup>2 - k * (?Y t)\<^sup>2"
  let ?\<phi> = "\<lambda>t. (?X t)\<^sup>2 + (?Y t)\<^sup>2"
  let ?Dfa = "\<lambda>t. - (H11 (a t) (b t) * fa (a t) (b t) + H12 (a t) (b t) * fb (a t) (b t))"
  let ?Dfb = "\<lambda>t. - (H12 (a t) (b t) * fa (a t) (b t) + H22 (a t) (b t) * fb (a t) (b t))"
  let ?DQ = "\<lambda>t. 2 * ?X t * (s1 * ?Dfa t + s2 * ?Dfb t)
      - k * (2 * ?Y t * (s1 * ?Dfb t - s2 * ?Dfa t))"
  have speed: "?\<phi> t = n2 * ((fa (a t) (b t))\<^sup>2 + (fb (a t) (b t))\<^sup>2)" for t
    unfolding X_def Y_def n2_def by (rule quarter_turn_norm)
  have dfa: "((\<lambda>r. fa (a r) (b r)) has_real_derivative ?Dfa t) (at t)" for t
    by (rule velocity_deriv(1)[OF orb UNIV_I])
  have dfb: "((\<lambda>r. fb (a r) (b r)) has_real_derivative ?Dfb t) (at t)" for t
    by (rule velocity_deriv(2)[OF orb UNIV_I])
  have dX: "(?X has_real_derivative s1 * ?Dfa t + s2 * ?Dfb t) (at t)" for t
    unfolding X_def by (rule DERIV_add[OF DERIV_cmult[OF dfa] DERIV_cmult[OF dfb]])
  have dY: "(?Y has_real_derivative s1 * ?Dfb t - s2 * ?Dfa t) (at t)" for t
    unfolding Y_def by (rule DERIV_diff[OF DERIV_cmult[OF dfb] DERIV_cmult[OF dfa]])
  have dQ: "(?Q has_real_derivative ?DQ t) (at t)" for t
    by (rule DERIV_diff[OF DERIV_sq[OF dX] DERIV_cmult[OF DERIV_sq[OF dY]]])
  have alg: "n2 * ?DQ t = - (2 * gss (a t) (b t) * (?X t)\<^sup>2
        + 2 * ((1 - k) * gsu (a t) (b t)) * ?X t * ?Y t
        + (- 2 * k * guu (a t) (b t)) * (?Y t)\<^sup>2)" for t
    unfolding n2_def X_def Y_def gss_def gsu_def guu_def by (rule cone_algebra)
  have scale: "d \<le> - (c / n2) * p" if "n2 * d \<le> - (c * p)" for d p :: real
    using that n2 by (simp add: field_simps)
  have rate: "\<exists>y. (?Q has_real_derivative y) (at t) \<and> y \<le> - (c / n2) * ?\<phi> t"
    if Kt: "K (a t) (b t)" for t
  proof -
    from C2[OF Kt] have p: "0 < 2 * gss (a t) (b t) - c"
      and det: "((1 - k) * gsu (a t) (b t))\<^sup>2
          \<le> (2 * gss (a t) (b t) - c) * (- 2 * k * guu (a t) (b t) - c)"
      by auto
    from pd2[OF p det, of "?X t" "?Y t"]
    have "c * ?\<phi> t \<le> 2 * gss (a t) (b t) * (?X t)\<^sup>2
        + 2 * ((1 - k) * gsu (a t) (b t)) * ?X t * ?Y t
        + (- 2 * k * guu (a t) (b t)) * (?Y t)\<^sup>2"
      by (simp add: algebra_simps)
    with alg[of t] have "n2 * ?DQ t \<le> - (c * ?\<phi> t)" by linarith
    then have "?DQ t \<le> - (c / n2) * ?\<phi> t" by (rule scale)
    with dQ[of t] show ?thesis by blast
  qed
  have pos\<phi>: "0 < ?\<phi> t" for t
  proof -
    have "0 < (fa (a t) (b t))\<^sup>2 + (fb (a t) (b t))\<^sup>2"
      using moving[of t] by (simp add: sum_power2_gt_zero_iff)
    with n2 show ?thesis unfolding speed by (rule mult_pos_pos)
  qed
  have limQ: "(?Q \<longlongrightarrow> 0) at_bot"
  proof -
    have lX: "(?X \<longlongrightarrow> s1 * 0 + s2 * 0) at_bot"
      unfolding X_def by (intro tendsto_add tendsto_mult tendsto_const lim_a lim_b)
    have lY: "(?Y \<longlongrightarrow> s1 * 0 - s2 * 0) at_bot"
      unfolding Y_def by (intro tendsto_diff tendsto_mult tendsto_const lim_a lim_b)
    have "(?Q \<longlongrightarrow> (s1 * 0 + s2 * 0)\<^sup>2 - k * (s1 * 0 - s2 * 0)\<^sup>2) at_bot"
      by (intro tendsto_diff tendsto_mult tendsto_power tendsto_const lX lY)
    then show ?thesis by simp
  qed
  have dom: "- ?Q t \<le> k * ?\<phi> t" for t
  proof -
    have "0 \<le> k * (?X t)\<^sup>2 + (?X t)\<^sup>2"
      using kpos by (intro add_nonneg_nonneg mult_nonneg_nonneg) auto
    then show ?thesis by (simp add: algebra_simps)
  qed
  have bdd\<phi>: "?\<phi> t \<le> n2 * \<Phi>" if "K (a t) (b t)" for t
    unfolding speed using C5[OF that] n2 by (intro mult_left_mono) auto
  have cone: "?Y t \<noteq> 0" if "?Q t < 0" for t
  proof
    assume "?Y t = 0"
    with that show False by simp
  qed
  have contY: "isCont ?Y t" for t by (rule DERIV_isCont[OF dY])
  have shut: "K (a t) (b t)" if before: "\<And>r. r < t \<Longrightarrow> K (a r) (b r)" for t
  proof -
    have "h1 (a t) (b t) \<le> 0" by (rule closed_left[OF c1]) (use before in \<open>simp add: K_def\<close>)
    moreover have "h2 (a t) (b t) \<le> 0"
      by (rule closed_left[OF c2]) (use before in \<open>simp add: K_def\<close>)
    moreover have "h3 (a t) (b t) \<le> 0"
      by (rule closed_left[OF c3]) (use before in \<open>simp add: K_def\<close>)
    moreover have "h4 (a t) (b t) \<le> 0"
      by (rule closed_left[OF c4]) (use before in \<open>simp add: K_def\<close>)
    ultimately show ?thesis by (simp add: K_def)
  qed
  have cn: "0 < c / n2" using cpos n2 by simp
  show ?thesis
  proof (rule cone_exit[where Q = ?Q and U = ?Y and \<phi> = ?\<phi> and inK = "\<lambda>t. K (a t) (b t)"
        and c = "c / n2" and \<mu> = k and \<Phi> = "n2 * \<Phi>",
        OF early shut rate pos\<phi> limQ dom bdd\<phi> cn kpos cone contY])
    fix \<tau>
    assume \<tau>0: "T0 \<le> \<tau>"
      and inK: "\<And>t. t \<le> \<tau> \<Longrightarrow> K (a t) (b t)"
      and negQ: "\<And>t. t \<le> \<tau> \<Longrightarrow> (X (a t) (b t))\<^sup>2 - k * (Y (a t) (b t))\<^sup>2 < 0"
      and sgn: "(\<forall>t\<le>\<tau>. 0 < Y (a t) (b t)) \<or> (\<forall>t\<le>\<tau>. Y (a t) (b t) < 0)"
      and out: "\<And>\<epsilon>. 0 < \<epsilon> \<Longrightarrow> \<exists>t. \<tau> < t \<and> t < \<tau> + \<epsilon> \<and> \<not> K (a t) (b t)"
    have K\<tau>: "K (a \<tau>) (b \<tau>)" by (rule inK[OF order_refl])
    have incone: "(X (a t) (b t))\<^sup>2 < k * (Y (a t) (b t))\<^sup>2" if "t \<le> \<tau>" for t
      using negQ[OF that] by simp
    have edge: "h1 (a \<tau>) (b \<tau>) = 0 \<or> h2 (a \<tau>) (b \<tau>) = 0
        \<or> h3 (a \<tau>) (b \<tau>) = 0 \<or> h4 (a \<tau>) (b \<tau>) = 0"
    proof (rule ccontr)
      assume "\<not> (h1 (a \<tau>) (b \<tau>) = 0 \<or> h2 (a \<tau>) (b \<tau>) = 0
        \<or> h3 (a \<tau>) (b \<tau>) = 0 \<or> h4 (a \<tau>) (b \<tau>) = 0)"
      with K\<tau> have n: "h1 (a \<tau>) (b \<tau>) < 0" "h2 (a \<tau>) (b \<tau>) < 0"
        "h3 (a \<tau>) (b \<tau>) < 0" "h4 (a \<tau>) (b \<tau>) < 0"
        by (auto simp: K_def)
      from neg_nearby[OF c1 n(1)] obtain d1 where d1: "0 < d1"
        "\<forall>r. \<bar>r - \<tau>\<bar> < d1 \<longrightarrow> h1 (a r) (b r) < 0" by blast
      from neg_nearby[OF c2 n(2)] obtain d2 where d2: "0 < d2"
        "\<forall>r. \<bar>r - \<tau>\<bar> < d2 \<longrightarrow> h2 (a r) (b r) < 0" by blast
      from neg_nearby[OF c3 n(3)] obtain d3 where d3: "0 < d3"
        "\<forall>r. \<bar>r - \<tau>\<bar> < d3 \<longrightarrow> h3 (a r) (b r) < 0" by blast
      from neg_nearby[OF c4 n(4)] obtain d4 where d4: "0 < d4"
        "\<forall>r. \<bar>r - \<tau>\<bar> < d4 \<longrightarrow> h4 (a r) (b r) < 0" by blast
      define d where "d = min (min d1 d2) (min d3 d4)"
      have d: "0 < d" using d1(1) d2(1) d3(1) d4(1) by (simp add: d_def)
      from out[OF d] obtain r where r: "\<tau> < r" "r < \<tau> + d" "\<not> K (a r) (b r)" by blast
      have near: "\<bar>r - \<tau>\<bar> < d1" "\<bar>r - \<tau>\<bar> < d2" "\<bar>r - \<tau>\<bar> < d3" "\<bar>r - \<tau>\<bar> < d4"
        using r(1,2) by (simp_all add: d_def)
      have "h1 (a r) (b r) < 0" using d1(2) near(1) by blast
      moreover have "h2 (a r) (b r) < 0" using d2(2) near(2) by blast
      moreover have "h3 (a r) (b r) < 0" using d3(2) near(3) by blast
      moreover have "h4 (a r) (b r) < 0" using d4(2) near(4) by blast
      ultimately have "K (a r) (b r)" by (simp add: K_def)
      with r(3) show False by simp
    qed
    have no2: "h2 (a \<tau>) (b \<tau>) \<noteq> 0"
    proof
      assume "h2 (a \<tau>) (b \<tau>) = 0"
      from side2[OF K\<tau> this] incone[OF order_refl] show False by linarith
    qed
    have no4: "h4 (a \<tau>) (b \<tau>) \<noteq> 0"
    proof
      assume "h4 (a \<tau>) (b \<tau>) = 0"
      from side4[OF K\<tau> this] incone[OF order_refl] show False by linarith
    qed
    have final: "(h1 (a \<tau>) (b \<tau>) = 0 \<and> (\<forall>t\<le>\<tau>. 0 < Y (a t) (b t)))
       \<or> (h3 (a \<tau>) (b \<tau>) = 0 \<and> (\<forall>t\<le>\<tau>. Y (a t) (b t) < 0))"
      using sgn
    proof
      assume up: "\<forall>t\<le>\<tau>. 0 < Y (a t) (b t)"
      then have y: "0 < Y (a \<tau>) (b \<tau>)" by simp
      have "h3 (a \<tau>) (b \<tau>) \<noteq> 0"
      proof
        assume "h3 (a \<tau>) (b \<tau>) = 0"
        from exit3[OF K\<tau> this] y show False by simp
      qed
      with edge no2 no4 have "h1 (a \<tau>) (b \<tau>) = 0" by simp
      with up show ?thesis by simp
    next
      assume dn: "\<forall>t\<le>\<tau>. Y (a t) (b t) < 0"
      then have y: "Y (a \<tau>) (b \<tau>) < 0" by simp
      have "h1 (a \<tau>) (b \<tau>) \<noteq> 0"
      proof
        assume "h1 (a \<tau>) (b \<tau>) = 0"
        from exit1[OF K\<tau> this] y show False by simp
      qed
      with edge no2 no4 have "h3 (a \<tau>) (b \<tau>) = 0" by simp
      with dn show ?thesis by simp
    qed
    show thesis
    proof (rule that[of \<tau>])
      show "T0 \<le> \<tau>" by (rule \<tau>0)
      show "K (a t) (b t)" if "t \<le> \<tau>" for t by (rule inK[OF that])
      show "(X (a t) (b t))\<^sup>2 < k * (Y (a t) (b t))\<^sup>2" if "t \<le> \<tau>" for t
        by (rule incone[OF that])
      show "(h1 (a \<tau>) (b \<tau>) = 0 \<and> (\<forall>t\<le>\<tau>. 0 < Y (a t) (b t)))
       \<or> (h3 (a \<tau>) (b \<tau>) = 0 \<and> (\<forall>t\<le>\<tau>. Y (a t) (b t) < 0))" by (rule final)
      show "\<exists>t. \<tau> < t \<and> t < \<tau> + \<epsilon> \<and> \<not> K (a t) (b t)" if "0 < \<epsilon>" for \<epsilon>
        by (rule out[OF that])
    qed
  qed
qed

end

end
