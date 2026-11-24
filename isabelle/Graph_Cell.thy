(*  spong: the graph cell, its checker and its soundness.  *)

theory Graph_Cell
  imports Checker
begin

text \<open>
  Where a branch runs along a slow curve the ladder uses a chart in which the
  branch is a graph $y = h(x)$, and a cell between the fences $y = h \pm e$ and
  two rungs $x = $ const. Here the cell is given by its two fences as
  polynomials in a parameter $s \in [0, 1]$ with $x = x_0 + w s$. The tests are
  those of the backend: the field crosses both fences inward and both rungs
  forward.
\<close>

section \<open>The first time a level is reached\<close>

lemma first_hit:
  fixes f :: "real \<Rightarrow> real"
  assumes c: "\<And>\<tau>. a \<le> \<tau> \<Longrightarrow> \<tau> \<le> b \<Longrightarrow> isCont f \<tau>"
    and ab: "a \<le> b" and fa: "f a \<le> y" and fb: "y \<le> f b"
  shows "\<exists>\<tau>. a \<le> \<tau> \<and> \<tau> \<le> b \<and> f \<tau> = y \<and> (\<forall>z. a \<le> z \<and> z \<le> \<tau> \<longrightarrow> f z \<le> y)"
proof -
  define S where "S = {\<tau>. a \<le> \<tau> \<and> \<tau> \<le> b \<and> y \<le> f \<tau>}"
  have ne: "S \<noteq> {}" using ab fb by (auto simp: S_def)
  have cont: "continuous_on {a..b} f" using c by (auto intro!: continuous_at_imp_continuous_on)
  have "closed (f -` {y..} \<inter> {a..b})"
    by (rule continuous_on_closed_vimage[OF closed_atLeastAtMost, THEN iffD1, rule_format,
          OF cont closed_atLeast])
  moreover have "S = {a..b} \<inter> (f -` {y..} \<inter> {a..b})" by (auto simp: S_def)
  ultimately have cp: "compact S" by (simp add: compact_Int_closed)
  from compact_attains_inf[OF cp ne] obtain m where mS: "m \<in> S" and low: "\<And>z. z \<in> S \<Longrightarrow> m \<le> z"
    by blast
  from mS have m: "a \<le> m" "m \<le> b" "y \<le> f m" by (simp_all add: S_def)
  have below: "f z < y" if "a \<le> z" "z < m" for z
  proof (rule ccontr)
    assume "\<not> f z < y"
    then have "z \<in> S" using that m by (simp add: S_def)
    from low[OF this] that show False by simp
  qed
  have top: "f m \<le> y"
  proof (rule ccontr)
    assume "\<not> f m \<le> y"
    then have gt: "y < f m" by simp
    have "\<exists>x. a \<le> x \<and> x \<le> m \<and> f x = y"
      by (rule IVT) (use fa gt m c in auto)
    then obtain x where x: "a \<le> x" "x \<le> m" "f x = y" by blast
    then have "x \<in> S" using m by (simp add: S_def)
    from low[OF this] x have "x = m" by simp
    with x gt show False by simp
  qed
  have "f z \<le> y" if "a \<le> z" "z \<le> m" for z
    using below[of z] top that by (cases "z = m") auto
  with m top show ?thesis by (intro exI[of _ m]) auto
qed

section \<open>The funnel with its entry\<close>

lemma pev_chain:
  "(f has_real_derivative D) (at x) \<Longrightarrow>
    ((\<lambda>x. pev p (f x)) has_real_derivative pev (pder p) (f x) * D) (at x)"
  by (rule DERIV_chain'[OF _ pev_pder])

lemma sign_div:
  fixes sg w e :: real
  assumes "0 < sg * w"
  shows "sg * e < 0 \<Longrightarrow> e / w < 0" and "0 < sg * e \<Longrightarrow> 0 < e / w"
proof -
  from assms have nz: "sg \<noteq> 0" "w \<noteq> 0" by auto
  have eq: "e / w = (sg * e) / (sg * w)" using nz by simp
  show "e / w < 0" if h: "sg * e < 0"
  proof -
    have "(sg * e) / (sg * w) < 0" by (rule divide_neg_pos[OF h assms])
    then show ?thesis by (simp only: eq)
  qed
  show "0 < e / w" if h: "0 < sg * e"
  proof -
    have "0 < (sg * e) / (sg * w)" by (rule divide_pos_pos[OF h assms])
    then show ?thesis by (simp only: eq)
  qed
qed

text \<open>
  Two fences $y = $ \<open>up\<close>$(s)$ and $y = $ \<open>lo\<close>$(s)$ over $x = x_0 + w s$, and
  the entry rung $s = 0$. If the motion crosses each fence inward and the rung
  forward, a point between the fences stays between them, and does not go back
  through the rung, for as long as it has not passed $s = 1$.
\<close>

lemma funnel:
  fixes cx cy fx fy :: "real \<Rightarrow> real" and up lo :: "real list"
  assumes dx: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> (cx has_real_derivative fx \<tau>) (at \<tau>)"
    and dy: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> (cy has_real_derivative fy \<tau>) (at \<tau>)"
    and sg: "0 < sg * w"
    and st: "0 \<le> s0" "s0 \<le> 1" "cx t0 = x0 + w * s0" "pev lo s0 \<le> cy t0" "cy t0 \<le> pev up s0"
    and ex: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> sg * cx \<tau> \<le> sg * (x0 + w)"
    and U: "\<And>\<tau> s. t0 \<le> \<tau> \<Longrightarrow> \<tau> < T \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> cx \<tau> = x0 + w * s
      \<Longrightarrow> cy \<tau> = pev up s \<Longrightarrow> sg * (w * fy \<tau> - pev (pder up) s * fx \<tau>) < 0"
    and Lw: "\<And>\<tau> s. t0 \<le> \<tau> \<Longrightarrow> \<tau> < T \<Longrightarrow> 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> cx \<tau> = x0 + w * s
      \<Longrightarrow> cy \<tau> = pev lo s \<Longrightarrow> 0 < sg * (w * fy \<tau> - pev (pder lo) s * fx \<tau>)"
    and R: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> < T \<Longrightarrow> cx \<tau> = x0 \<Longrightarrow> pev lo 0 \<le> cy \<tau>
      \<Longrightarrow> cy \<tau> \<le> pev up 0 \<Longrightarrow> 0 < sg * fx \<tau>"
    and t: "t0 \<le> t" "t \<le> T"
  shows "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> cx t = x0 + w * s \<and> pev lo s \<le> cy t \<and> cy t \<le> pev up s"
proof -
  from sg have nz: "sg \<noteq> 0" "w \<noteq> 0" by auto
  define \<sigma> where "\<sigma> = (\<lambda>\<tau>. (cx \<tau> - x0) / w)"
  have cxs: "cx \<tau> = x0 + w * \<sigma> \<tau>" for \<tau> using nz by (simp add: \<sigma>_def)
  have s1: "\<sigma> \<tau> \<le> 1" if "t0 \<le> \<tau>" "\<tau> \<le> T" for \<tau>
  proof -
    from ex[OF that] have "sg * w * \<sigma> \<tau> \<le> sg * w * 1" by (simp add: cxs[of \<tau>] algebra_simps)
    then show ?thesis using sg by (simp only: mult_le_cancel_left_pos)
  qed
  define \<phi>u where "\<phi>u = (\<lambda>\<tau>. cy \<tau> - pev up (\<sigma> \<tau>))"
  define \<phi>l where "\<phi>l = (\<lambda>\<tau>. pev lo (\<sigma> \<tau>) - cy \<tau>)"
  define \<phi>e where "\<phi>e = (\<lambda>\<tau>. - \<sigma> \<tau>)"
  define \<phi> where "\<phi> = (\<lambda>j::nat. if j = 0 then \<phi>u else if j = 1 then \<phi>l else \<phi>e)"
  define \<phi>' where "\<phi>' = (\<lambda>(j::nat) \<tau>. if j = 0 then fy \<tau> - pev (pder up) (\<sigma> \<tau>) * (fx \<tau> / w)
    else if j = 1 then pev (pder lo) (\<sigma> \<tau>) * (fx \<tau> / w) - fy \<tau> else - (fx \<tau> / w))"
  have \<phi>0: "\<phi> 0 = \<phi>u" and \<phi>1: "\<phi> 1 = \<phi>l" "\<phi> (Suc 0) = \<phi>l" and \<phi>2: "\<phi> 2 = \<phi>e"
    by (simp_all add: \<phi>_def)
  have d\<sigma>: "(\<sigma> has_real_derivative fx \<tau> / w) (at \<tau>)" if "t0 \<le> \<tau>" "\<tau> \<le> T" for \<tau>
    unfolding \<sigma>_def using DERIV_cdivide[OF DERIV_diff[OF dx[OF that] DERIV_const[of x0]], of w]
    by simp
  have J: "j = 0 \<or> j = 1 \<or> j = 2" if "j \<in> {0, 1, 2::nat}" for j using that by auto
  have all: "\<phi> j t \<le> 0" if "j \<in> {0, 1, 2::nat}" for j
  proof (rule barriers[where \<phi> = \<phi> and \<phi>' = \<phi>' and J = "{0, 1, 2::nat}" and ?t0.0 = t0 and T = T,
        OF _ _ _ _ that t])
    show "finite {0, 1, 2::nat}" by simp
  next
    fix j \<tau> assume j: "j \<in> {0, 1, 2::nat}" and \<tau>: "t0 \<le> \<tau>" "\<tau> \<le> T"
    note ds = d\<sigma>[OF \<tau>] and dc = dy[OF \<tau>]
    from J[OF j] show "(\<phi> j has_real_derivative \<phi>' j \<tau>) (at \<tau>)"
    proof (elim disjE)
      assume "j = 0"
      then show ?thesis unfolding \<phi>_def \<phi>'_def \<phi>u_def
        using DERIV_diff[OF dc pev_chain[OF ds, of up]] by simp
    next
      assume "j = 1"
      then show ?thesis unfolding \<phi>_def \<phi>'_def \<phi>l_def
        using DERIV_diff[OF pev_chain[OF ds, of lo] dc] by simp
    next
      assume "j = 2"
      then show ?thesis unfolding \<phi>_def \<phi>'_def \<phi>e_def
        using DERIV_minus[OF ds] by simp
    qed
  next
    fix j assume j: "j \<in> {0, 1, 2::nat}"
    have "\<sigma> t0 = s0" using st(3) nz by (simp add: \<sigma>_def)
    then show "\<phi> j t0 \<le> 0" using J[OF j] st by (auto simp: \<phi>_def \<phi>u_def \<phi>l_def \<phi>e_def)
  next
    fix j \<tau> assume j: "j \<in> {0, 1, 2::nat}" and \<tau>: "t0 \<le> \<tau>" "\<tau> < T" and z: "\<phi> j \<tau> = 0"
      and le: "\<And>k. k \<in> {0, 1, 2::nat} \<Longrightarrow> \<phi> k \<tau> \<le> 0"
    from le[of 0] le[of 1] le[of 2]
    have b: "cy \<tau> \<le> pev up (\<sigma> \<tau>)" "pev lo (\<sigma> \<tau>) \<le> cy \<tau>" "0 \<le> \<sigma> \<tau>"
      by (simp_all add: \<phi>0 \<phi>1 \<phi>2 \<phi>u_def \<phi>l_def \<phi>e_def)
    have b1: "\<sigma> \<tau> \<le> 1" by (rule s1) (use \<tau> in auto)
    from J[OF j] show "\<phi>' j \<tau> < 0"
    proof (elim disjE)
      assume j0: "j = 0"
      with z have "cy \<tau> = pev up (\<sigma> \<tau>)" by (simp add: \<phi>0 \<phi>u_def)
      from U[OF \<tau> b(3) b1 cxs this]
      have "(w * fy \<tau> - pev (pder up) (\<sigma> \<tau>) * fx \<tau>) / w < 0" by (rule sign_div(1)[OF sg])
      then show ?thesis using nz j0 by (simp add: \<phi>'_def diff_divide_distrib)
    next
      assume j1: "j = 1"
      with z have "cy \<tau> = pev lo (\<sigma> \<tau>)" by (simp add: \<phi>1 \<phi>l_def)
      from Lw[OF \<tau> b(3) b1 cxs this]
      have "0 < (w * fy \<tau> - pev (pder lo) (\<sigma> \<tau>) * fx \<tau>) / w" by (rule sign_div(2)[OF sg])
      then show ?thesis using nz j1 by (simp add: \<phi>'_def diff_divide_distrib)
    next
      assume j2: "j = 2"
      with z have s: "\<sigma> \<tau> = 0" by (simp add: \<phi>2 \<phi>e_def)
      then have "cx \<tau> = x0" using cxs[of \<tau>] by simp
      from R[OF \<tau> this] b s have "0 < sg * fx \<tau>" by simp
      then have "0 < fx \<tau> / w" by (rule sign_div(2)[OF sg])
      then show ?thesis using j2 by (simp add: \<phi>'_def)
    qed
  qed
  from all[of 0] all[of 1] all[of 2]
  have "cy t \<le> pev up (\<sigma> t)" "pev lo (\<sigma> t) \<le> cy t" "0 \<le> \<sigma> t"
    by (simp_all add: \<phi>0 \<phi>1 \<phi>2 \<phi>u_def \<phi>l_def \<phi>e_def)
  moreover have "\<sigma> t \<le> 1" by (rule s1[OF t])
  ultimately show ?thesis using cxs[of t] by (intro exI[of _ "\<sigma> t"]) simp
qed

section \<open>The cell and its tests\<close>

datatype gcell = GCell (gxb: bool) (gsg: real) (gx0: real) (gw: real)
  (gup: "real list") (glo: "real list")

text \<open>
  \<open>gxb\<close>: the chart coordinate $x$ is $b$ (otherwise $a$). \<open>gsg\<close>: the sign of
  $w$, the direction of travel. A fence with ordinate polynomial \<open>yl\<close> as an
  arc in $(a, b)$:
\<close>

definition gfu :: "gcell \<Rightarrow> real list \<Rightarrow> real list"
  where "gfu G yl = (if gxb G then yl else [gx0 G, gw G])"

definition gfv :: "gcell \<Rightarrow> real list \<Rightarrow> real list"
  where "gfv G yl = (if gxb G then [gx0 G, gw G] else yl)"

text \<open>The rung at $s_0$: the travel component of $F$ has the sign of $w$ on it.\<close>

definition grung :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> gcell \<Rightarrow> real \<Rightarrow> bool"
  where "grung d pA pB G s0 = (let y0 = pev (glo G) s0; y1 = pev (gup G) s0;
      xr = gx0 G + gw G * s0; yl = [y0, y1 - y0] in
    y0 < y1 \<and> pos01 d (smul (gsg G) (if gxb G then fb_p pA pB yl [xr] else fa_p pA pB [xr] yl)))"

definition gcell_ok :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> gcell \<Rightarrow> bool"
  where "gcell_ok d pA pB G = (0 < gsg G * gw G
    \<and> pos01 d (smul (gsg G * (if gxb G then 1 else - 1))
        (crs_p pA pB (gfu G (gup G)) (gfv G (gup G))))
    \<and> pos01 d (smul (- (gsg G * (if gxb G then 1 else - 1)))
        (crs_p pA pB (gfu G (glo G)) (gfv G (glo G))))
    \<and> grung d pA pB G 0 \<and> grung d pA pB G 1)"

text \<open>Consecutive cells of one chart: the exit rung of one is the entry rung of the next.\<close>

definition glink :: "gcell \<Rightarrow> gcell \<Rightarrow> bool"
  where "glink G G' = (gxb G' = gxb G \<and> gsg G' = gsg G \<and> gx0 G' = gx0 G + gw G
    \<and> pev (gup G') 0 = pev (gup G) 1 \<and> pev (glo G') 0 = pev (glo G) 1)"

fun gchain_ok :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> gcell list \<Rightarrow> bool" where
  "gchain_ok d pA pB [] = False"
| "gchain_ok d pA pB [G] = gcell_ok d pA pB G"
| "gchain_ok d pA pB (G # G' # Gs) = (gcell_ok d pA pB G \<and> glink G G' \<and> gchain_ok d pA pB (G' # Gs))"

text \<open>
  No critical point in a cell. The critical points of the loss are the points
  $a = B/A$ at the real roots of $B\,N$, $N = A'B - 2B'A$; so a cell whose
  $b$-values lie in an interval on which $B\,N$ keeps one sign holds none.
  \<open>gfree\<close> also asks that the fences do not meet.
\<close>

definition bn_p :: "real list \<Rightarrow> real list \<Rightarrow> real list"
  where "bn_p pA pB = pmul pB (psub (pmul (pder pA) pB) (smul 2 (pmul (pder pB) pA)))"

definition free_on :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "free_on d pA pB lo hi = (pos_on d (bn_p pA pB) lo hi \<or> neg_on d (bn_p pA pB) lo hi)"

definition gfree :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> gcell \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "gfree d pA pB G lo hi = (free_on d pA pB lo hi \<and> pos01 d (psub (gup G) (glo G))
    \<and> (if gxb G then lo \<le> gx0 G \<and> gx0 G \<le> hi \<and> lo \<le> gx0 G + gw G \<and> gx0 G + gw G \<le> hi
       else pos01 d (psub (glo G) [lo]) \<and> pos01 d (psub [hi] (gup G))))"

text \<open>A chain of cells, each with the interval of $b$ that shows it free of critical points.\<close>

definition gchain_free :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> (gcell \<times> real \<times> real) list \<Rightarrow> bool"
  where "gchain_free d pA pB cs = (gchain_ok d pA pB (map fst cs)
    \<and> list_all (\<lambda>(G, lo, hi). gfree d pA pB G lo hi) cs)"

lemma abs_mult_le:
  fixes x y :: real
  assumes "\<bar>x\<bar> \<le> X" "\<bar>y\<bar> \<le> Y"
  shows "\<bar>x * y\<bar> \<le> X * Y"
proof -
  have "0 \<le> X" using assms(1) by linarith
  show ?thesis unfolding abs_mult by (rule mult_mono) (use assms \<open>0 \<le> X\<close> in auto)
qed

lemma poly_bound:
  assumes "lo \<le> hi"
  shows "\<exists>M. \<forall>x. lo \<le> x \<and> x \<le> hi \<longrightarrow> \<bar>pev r x\<bar> \<le> M"
proof -
  have "\<forall>x. lo \<le> x \<and> x \<le> hi \<longrightarrow> isCont (\<lambda>x. \<bar>pev r x\<bar>) x"
    by (intro allI impI isCont_rabs pev_cont)
  from isCont_bounded[OF assms this] show ?thesis .
qed

lemma poly_low:
  assumes lh: "lo \<le> hi" and nz: "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> pev r x \<noteq> 0"
  shows "\<exists>\<beta>>0. \<forall>x. lo \<le> x \<and> x \<le> hi \<longrightarrow> \<beta> \<le> \<bar>pev r x\<bar>"
proof -
  have "\<forall>x. lo \<le> x \<and> x \<le> hi \<longrightarrow> isCont (\<lambda>x. \<bar>pev r x\<bar>) x"
    by (intro allI impI isCont_rabs pev_cont)
  from isCont_eq_Lb[OF lh this] obtain M where M: "\<forall>x. lo \<le> x \<and> x \<le> hi \<longrightarrow> M \<le> \<bar>pev r x\<bar>"
    and at: "\<exists>x. lo \<le> x \<and> x \<le> hi \<and> \<bar>pev r x\<bar> = M" by blast
  from at nz have "0 < M" by auto
  with M show ?thesis by blast
qed

text \<open>
  An edge in a cell: a straight segment, from $(p_0, q_0)$ to $(p_1, q_1)$,
  every point of which is over the stretch and strictly between the fences.
  This is how a launch block hands its exit edge to a graph cell.
\<close>

definition gedge :: "nat \<Rightarrow> gcell \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "gedge d G p0 q0 p1 q1 = (let x0 = (if gxb G then q0 else p0); x1 = (if gxb G then q1 else p1);
      y0 = (if gxb G then p0 else q0); y1 = (if gxb G then p1 else q1);
      s0 = (x0 - gx0 G) / gw G; s1 = (x1 - gx0 G) / gw G in
    gw G \<noteq> 0 \<and> 0 \<le> s0 \<and> s0 \<le> 1 \<and> 0 \<le> s1 \<and> s1 \<le> 1
    \<and> pos01 d (psub (pcomp (gup G) [s0, s1 - s0]) [y0, y1 - y0])
    \<and> pos01 d (psub [y0, y1 - y0] (pcomp (glo G) [s0, s1 - s0])))"

lemma between_ge:
  fixes lo hi p u w \<beta> :: real
  assumes "lo \<le> p" "p \<le> hi" "\<beta> \<le> u - lo * w" "\<beta> \<le> u - hi * w"
  shows "\<beta> \<le> u - p * w"
proof (cases "0 \<le> w")
  case True
  have "p * w \<le> hi * w" by (rule mult_right_mono[OF assms(2) True])
  then show ?thesis using assms(4) by linarith
next
  case False
  then have "w \<le> 0" by simp
  have "p * w \<le> lo * w" by (rule mult_right_mono_neg[OF assms(1) \<open>w \<le> 0\<close>])
  then show ?thesis using assms(3) by linarith
qed

lemma pos_on_low:
  assumes "pos_on d r lo hi"
  shows "\<exists>\<beta>>0. \<forall>x. lo \<le> x \<and> x \<le> hi \<longrightarrow> \<beta> \<le> pev r x"
proof -
  from assms have lh: "lo \<le> hi" by (simp add: pos_on_def)
  have p: "0 < pev r x" if "lo \<le> x" "x \<le> hi" for x by (rule pos_on_sound[OF assms that])
  have "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> pev r x \<noteq> 0" using p by fastforce
  from poly_low[OF lh this] obtain \<beta> where b: "0 < \<beta>" "\<forall>x. lo \<le> x \<and> x \<le> hi \<longrightarrow> \<beta> \<le> \<bar>pev r x\<bar>"
    by blast
  show ?thesis
  proof (rule exI[of _ \<beta>], intro conjI allI impI)
    show "0 < \<beta>" by fact
  next
    fix x assume x: "lo \<le> x \<and> x \<le> hi"
    with b(2) have "\<beta> \<le> \<bar>pev r x\<bar>" by blast
    moreover have "0 < pev r x" using p x by blast
    ultimately show "\<beta> \<le> pev r x" by simp
  qed
qed

lemma sq_bound:
  fixes s x y \<kappa> :: real
  assumes "s = 1 \<or> s = - 1" "0 < \<kappa>" "\<kappa> \<le> s * x"
  shows "\<kappa>\<^sup>2 \<le> x\<^sup>2 + y\<^sup>2"
proof -
  have "\<kappa>\<^sup>2 \<le> (s * x)\<^sup>2" by (rule power_mono) (use assms in auto)
  moreover have "(s * x)\<^sup>2 = x\<^sup>2" using assms(1) by (auto simp: power_mult_distrib)
  ultimately show ?thesis using zero_le_power2[of y] by linarith
qed

lemma pos_min_list:
  fixes P :: "'x \<Rightarrow> real \<Rightarrow> bool"
  assumes ex: "\<And>x. x \<in> set xs \<Longrightarrow> \<exists>c>0. P x c"
    and mono: "\<And>x c c'. P x c \<Longrightarrow> 0 < c' \<Longrightarrow> c' \<le> c \<Longrightarrow> P x c'"
  shows "\<exists>c>0. \<forall>x\<in>set xs. P x c"
  using ex
proof (induction xs)
  case Nil
  show ?case by (rule exI[of _ 1]) simp
next
  case (Cons x xs)
  from Cons.prems[of x] obtain c1 where c1: "0 < c1" "P x c1" by auto
  have "\<exists>c>0. \<forall>x\<in>set xs. P x c" by (rule Cons.IH) (use Cons.prems in auto)
  then obtain c2 where c2: "0 < c2" "\<forall>x\<in>set xs. P x c2" by blast
  show ?case
  proof (rule exI[of _ "min c1 c2"], intro conjI ballI)
    show "0 < min c1 c2" using c1 c2 by simp
  next
    fix y assume "y \<in> set (x # xs)"
    then consider "y = x" | "y \<in> set xs" by auto
    then show "P y (min c1 c2)"
    proof cases
      case 1
      then show ?thesis using mono[OF c1(2), of "min c1 c2"] c1 c2 by simp
    next
      case 2
      with c2 have "P y c2" by blast
      from mono[OF this, of "min c1 c2"] c1 c2 show ?thesis by simp
    qed
  qed
qed

section \<open>Soundness\<close>

context model
begin

definition gcx :: "gcell \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
  where "gcx G p q = (if gxb G then q else p)"

definition gcy :: "gcell \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
  where "gcy G p q = (if gxb G then p else q)"

text \<open>In the cell: over the stretch and between the fences.\<close>

definition gstate :: "gcell \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "gstate G p q \<longleftrightarrow> (\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> gcx G p q = gx0 G + gw G * s
    \<and> pev (glo G) s \<le> gcy G p q \<and> gcy G p q \<le> pev (gup G) s)"

lemma grung_sound:
  assumes r: "grung d pA pB G s0" and y: "pev (glo G) s0 \<le> y" "y \<le> pev (gup G) s0"
  shows "0 < gsg G * (if gxb G then Fb y (gx0 G + gw G * s0) else Fa (gx0 G + gw G * s0) y)"
proof -
  define y0 where "y0 = pev (glo G) s0"
  define y1 where "y1 = pev (gup G) s0"
  from r have lt: "y0 < y1"
    and P: "pos01 d (smul (gsg G) (if gxb G then fb_p pA pB [y0, y1 - y0] [gx0 G + gw G * s0]
        else fa_p pA pB [gx0 G + gw G * s0] [y0, y1 - y0]))"
    by (auto simp: grung_def Let_def y0_def y1_def)
  define r where "r = (y - y0) / (y1 - y0)"
  have r01: "0 \<le> r" "r \<le> 1" using lt y by (simp_all add: r_def y0_def y1_def)
  have yr: "y0 + r * (y1 - y0) = y" using lt by (simp add: r_def)
  from pos01_sound[OF P r01] show ?thesis by (cases "gxb G") (simp_all add: yr)
qed

text \<open>
  One cell: an orbit in the cell stays in it, and does not go back through the
  entry rung, for as long as it has not passed the exit rung.
\<close>

theorem gcell_sound:
  assumes ok: "gcell_ok d pA pB G" and orb: "orbit_on {t0..T} a b"
    and st: "gstate G (a t0) (b t0)"
    and ex: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> gsg G * gcx G (a \<tau>) (b \<tau>) \<le> gsg G * (gx0 G + gw G)"
    and t: "t0 \<le> t" "t \<le> T"
  shows "gstate G (a t) (b t)"
proof -
  from ok have sg: "0 < gsg G * gw G"
    and cu: "pos01 d (smul (gsg G * (if gxb G then 1 else - 1))
        (crs_p pA pB (gfu G (gup G)) (gfv G (gup G))))"
    and cl: "pos01 d (smul (- (gsg G * (if gxb G then 1 else - 1)))
        (crs_p pA pB (gfu G (glo G)) (gfv G (glo G))))"
    and r0: "grung d pA pB G 0" by (simp_all add: gcell_ok_def)
  have da: "(a has_real_derivative Fa (a \<tau>) (b \<tau>)) (at \<tau>)"
    and db: "(b has_real_derivative Fb (a \<tau>) (b \<tau>)) (at \<tau>)" if "t0 \<le> \<tau>" "\<tau> \<le> T" for \<tau>
    using orb that by (auto simp: orbit_on_def Fa_def Fb_def)
  from st obtain s0 where s0: "0 \<le> s0" "s0 \<le> 1" "gcx G (a t0) (b t0) = gx0 G + gw G * s0"
    "pev (glo G) s0 \<le> gcy G (a t0) (b t0)" "gcy G (a t0) (b t0) \<le> pev (gup G) s0"
    by (auto simp: gstate_def)
  show ?thesis
  proof (cases "gxb G")
    case False
    have "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> a t = gx0 G + gw G * s \<and> pev (glo G) s \<le> b t \<and> b t \<le> pev (gup G) s"
    proof (rule funnel[where cx = a and cy = b and fx = "\<lambda>\<tau>. Fa (a \<tau>) (b \<tau>)"
          and fy = "\<lambda>\<tau>. Fb (a \<tau>) (b \<tau>)" and sg = "gsg G" and ?t0.0 = t0 and T = T and ?s0.0 = s0,
          OF da db sg s0(1,2) _ _ _ _ _ _ _ t])
      show "a t0 = gx0 G + gw G * s0" "pev (glo G) s0 \<le> b t0" "b t0 \<le> pev (gup G) s0"
        using s0 False by (simp_all add: gcx_def gcy_def)
    next
      fix \<tau> assume "t0 \<le> \<tau>" "\<tau> \<le> T"
      from ex[OF this] False show "gsg G * a \<tau> \<le> gsg G * (gx0 G + gw G)" by (simp add: gcx_def)
    next
      fix \<tau> s assume s: "0 \<le> s" "s \<le> 1" and p: "a \<tau> = gx0 G + gw G * s" "b \<tau> = pev (gup G) s"
      from pos01_sound[OF cu s] False p
      show "gsg G * (gw G * Fb (a \<tau>) (b \<tau>) - pev (pder (gup G)) s * Fa (a \<tau>) (b \<tau>)) < 0"
        by (simp add: crs_ev gfu_def gfv_def algebra_simps)
    next
      fix \<tau> s assume s: "0 \<le> s" "s \<le> 1" and p: "a \<tau> = gx0 G + gw G * s" "b \<tau> = pev (glo G) s"
      from pos01_sound[OF cl s] False p
      show "0 < gsg G * (gw G * Fb (a \<tau>) (b \<tau>) - pev (pder (glo G)) s * Fa (a \<tau>) (b \<tau>))"
        by (simp add: crs_ev gfu_def gfv_def algebra_simps)
    next
      fix \<tau> assume p: "a \<tau> = gx0 G" and y: "pev (glo G) 0 \<le> b \<tau>" "b \<tau> \<le> pev (gup G) 0"
      from grung_sound[OF r0 y] False p show "0 < gsg G * Fa (a \<tau>) (b \<tau>)" by simp
    qed
    then show ?thesis using False by (simp add: gstate_def gcx_def gcy_def)
  next
    case True
    have "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> b t = gx0 G + gw G * s \<and> pev (glo G) s \<le> a t \<and> a t \<le> pev (gup G) s"
    proof (rule funnel[where cx = b and cy = a and fx = "\<lambda>\<tau>. Fb (a \<tau>) (b \<tau>)"
          and fy = "\<lambda>\<tau>. Fa (a \<tau>) (b \<tau>)" and sg = "gsg G" and ?t0.0 = t0 and T = T and ?s0.0 = s0,
          OF db da sg s0(1,2) _ _ _ _ _ _ _ t])
      show "b t0 = gx0 G + gw G * s0" "pev (glo G) s0 \<le> a t0" "a t0 \<le> pev (gup G) s0"
        using s0 True by (simp_all add: gcx_def gcy_def)
    next
      fix \<tau> assume "t0 \<le> \<tau>" "\<tau> \<le> T"
      from ex[OF this] True show "gsg G * b \<tau> \<le> gsg G * (gx0 G + gw G)" by (simp add: gcx_def)
    next
      fix \<tau> s assume s: "0 \<le> s" "s \<le> 1" and p: "b \<tau> = gx0 G + gw G * s" "a \<tau> = pev (gup G) s"
      from pos01_sound[OF cu s] True p
      show "gsg G * (gw G * Fa (a \<tau>) (b \<tau>) - pev (pder (gup G)) s * Fb (a \<tau>) (b \<tau>)) < 0"
        by (simp add: crs_ev gfu_def gfv_def algebra_simps)
    next
      fix \<tau> s assume s: "0 \<le> s" "s \<le> 1" and p: "b \<tau> = gx0 G + gw G * s" "a \<tau> = pev (glo G) s"
      from pos01_sound[OF cl s] True p
      show "0 < gsg G * (gw G * Fa (a \<tau>) (b \<tau>) - pev (pder (glo G)) s * Fb (a \<tau>) (b \<tau>))"
        by (simp add: crs_ev gfu_def gfv_def algebra_simps)
    next
      fix \<tau> assume p: "b \<tau> = gx0 G" and y: "pev (glo G) 0 \<le> a \<tau>" "a \<tau> \<le> pev (gup G) 0"
      from grung_sound[OF r0 y] True p show "0 < gsg G * Fb (a \<tau>) (b \<tau>)" by simp
    qed
    then show ?thesis using True by (simp add: gstate_def gcx_def gcy_def)
  qed
qed


text \<open>A point of a cell on its exit rung is in the next cell, on its entry rung.\<close>

lemma gstate_link:
  assumes lk: "glink G G'" and sg: "0 < gsg G * gw G" and st: "gstate G p q"
    and x: "gcx G p q = gx0 G + gw G"
  shows "gstate G' p q"
proof -
  from sg have nz: "gw G \<noteq> 0" by auto
  from st obtain s where s: "gcx G p q = gx0 G + gw G * s"
    "pev (glo G) s \<le> gcy G p q" "gcy G p q \<le> pev (gup G) s" by (auto simp: gstate_def)
  from s(1) x nz have "s = 1" by simp
  with s lk x show ?thesis
    by (intro gstate_def[THEN iffD2] exI[of _ 0]) (simp add: glink_def gcx_def gcy_def)
qed

text \<open>
  A chain of cells of one chart: an orbit in the first cell is in one of the
  cells for as long as it has not passed the exit rung of the last.
\<close>

theorem gchain_sound:
  assumes ok: "gchain_ok d pA pB Gs" and orb: "orbit_on {t0..T} a b"
    and st: "gstate (hd Gs) (a t0) (b t0)"
    and ex: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> gsg (last Gs) * gcx (last Gs) (a \<tau>) (b \<tau>)
      \<le> gsg (last Gs) * (gx0 (last Gs) + gw (last Gs))"
    and t: "t0 \<le> t" "t \<le> T"
  shows "\<exists>G \<in> set Gs. gstate G (a t) (b t)"
  using ok orb st ex t
proof (induction Gs arbitrary: t0)
  case Nil
  then show ?case by simp
next
  case (Cons G Gs)
  note IH = Cons.IH and ok = Cons.prems(1) and orb = Cons.prems(2) and ex = Cons.prems(4)
    and t = Cons.prems(5,6)
  from Cons.prems(3) have st: "gstate G (a t0) (b t0)" by simp
  have okG: "gcell_ok d pA pB G" using ok by (cases Gs) simp_all
  then have sg: "0 < gsg G * gw G" by (simp add: gcell_ok_def)
  show ?case
  proof (cases Gs)
    case Nil
    have "gstate G (a t) (b t)"
      by (rule gcell_sound[OF okG orb st _ t]) (use ex Nil in auto)
    then show ?thesis by simp
  next
    case (Cons G' Gs')
    from ok Cons have lk: "glink G G'" and ok': "gchain_ok d pA pB Gs" by simp_all
    define f where "f = (\<lambda>\<tau>. gsg G * gcx G (a \<tau>) (b \<tau>))"
    define y where "y = gsg G * (gx0 G + gw G)"
    have da: "(a has_real_derivative Fa (a \<tau>) (b \<tau>)) (at \<tau>)"
      and db: "(b has_real_derivative Fb (a \<tau>) (b \<tau>)) (at \<tau>)" if "t0 \<le> \<tau>" "\<tau> \<le> T" for \<tau>
      using orb that by (auto simp: orbit_on_def Fa_def Fb_def)
    have cont: "isCont f \<tau>" if "t0 \<le> \<tau>" "\<tau> \<le> T" for \<tau>
      unfolding f_def gcx_def
      using DERIV_isCont[OF da[OF that]] DERIV_isCont[OF db[OF that]] by (cases "gxb G") simp_all
    show ?thesis
    proof (cases "\<forall>\<tau>. t0 \<le> \<tau> \<and> \<tau> \<le> t \<longrightarrow> f \<tau> \<le> y")
      case True
      have o: "orbit_on {t0..t} a b" by (rule orbit_on_subset[OF orb]) (use t in auto)
      have "gstate G (a t) (b t)"
        by (rule gcell_sound[OF okG o st]) (use True t in \<open>auto simp: f_def y_def\<close>)
      then show ?thesis by simp
    next
      case False
      then obtain \<tau>0 where \<tau>0: "t0 \<le> \<tau>0" "\<tau>0 \<le> t" "y < f \<tau>0" by auto
      from st obtain s0 where s0: "s0 \<le> 1" "gcx G (a t0) (b t0) = gx0 G + gw G * s0"
        by (auto simp: gstate_def)
      have "gsg G * gw G * s0 \<le> gsg G * gw G * 1" using sg s0(1) by (simp only: mult_le_cancel_left_pos)
      then have f0: "f t0 \<le> y" by (simp add: f_def y_def s0(2) algebra_simps)
      have "\<exists>\<tau>. t0 \<le> \<tau> \<and> \<tau> \<le> \<tau>0 \<and> f \<tau> = y \<and> (\<forall>z. t0 \<le> z \<and> z \<le> \<tau> \<longrightarrow> f z \<le> y)"
        by (rule first_hit) (use cont \<tau>0 t f0 in auto)
      then obtain \<tau>1 where \<tau>1: "t0 \<le> \<tau>1" "\<tau>1 \<le> \<tau>0" "f \<tau>1 = y"
        and bel: "\<And>z. t0 \<le> z \<Longrightarrow> z \<le> \<tau>1 \<Longrightarrow> f z \<le> y" by blast
      have o1: "orbit_on {t0..\<tau>1} a b" by (rule orbit_on_subset[OF orb]) (use \<tau>1 \<tau>0 t in auto)
      have s1: "gstate G (a \<tau>1) (b \<tau>1)"
        by (rule gcell_sound[OF okG o1 st]) (use bel \<tau>1 in \<open>auto simp: f_def y_def\<close>)
      from sg have "gsg G \<noteq> 0" by auto
      with \<tau>1(3) have x1: "gcx G (a \<tau>1) (b \<tau>1) = gx0 G + gw G" by (simp add: f_def y_def)
      have s2: "gstate G' (a \<tau>1) (b \<tau>1)" by (rule gstate_link[OF lk sg s1 x1])
      have o2: "orbit_on {\<tau>1..T} a b" by (rule orbit_on_subset[OF orb]) (use \<tau>1 in auto)
      have "\<exists>G'' \<in> set Gs. gstate G'' (a t) (b t)"
        by (rule IH[OF ok' o2]) (use s2 Cons ex \<tau>1 \<tau>0 t in auto)
      then show ?thesis by auto
    qed
  qed
qed


section \<open>Reaching the end\<close>

text \<open>
  This is a gradient flow: an orbit cannot stay for ever in a set on which the
  loss is bounded below and $|F|^2$ is bounded away from zero.
\<close>

lemma no_stay:
  assumes orb: "orbit_on {t0..} a b" and c: "0 < c"
    and rate: "\<And>t. t0 \<le> t \<Longrightarrow> c \<le> (Fa (a t) (b t))\<^sup>2 + (Fb (a t) (b t))\<^sup>2"
    and low: "\<And>t. t0 \<le> t \<Longrightarrow> m \<le> L (a t) (b t)"
  shows False
proof -
  define T where "T = t0 + (L (a t0) (b t0) - m) / c + 1"
  have m0: "m \<le> L (a t0) (b t0)" by (rule low) simp
  have "0 \<le> (L (a t0) (b t0) - m) / c" using m0 c by simp
  then have T0: "t0 \<le> T" by (simp add: T_def)
  define h where "h = (\<lambda>t. L (a t) (b t) + c * t)"
  have "h T \<le> h t0"
  proof (rule DERIV_nonpos_imp_nonincreasing[OF T0])
    fix x assume x: "t0 \<le> x" "x \<le> T"
    then have "x \<in> {t0..}" by simp
    from dissipation[OF orb this]
    have d: "((\<lambda>s. L (a s) (b s)) has_real_derivative
        - (Fa (a x) (b x))\<^sup>2 - (Fb (a x) (b x))\<^sup>2) (at x)" by (simp add: Fa_def Fb_def)
    have "(h has_real_derivative - (Fa (a x) (b x))\<^sup>2 - (Fb (a x) (b x))\<^sup>2 + c) (at x)"
      unfolding h_def by (rule DERIV_add[OF d DERIV_cmult_Id])
    moreover have "- (Fa (a x) (b x))\<^sup>2 - (Fb (a x) (b x))\<^sup>2 + c \<le> 0" using rate[OF x(1)] by simp
    ultimately show "\<exists>y. (h has_real_derivative y) (at x) \<and> y \<le> 0" by blast
  qed
  then have 1: "L (a T) (b T) + c * (T - t0) \<le> L (a t0) (b t0)" by (simp add: h_def algebra_simps)
  have e: "c * (T - t0) = L (a t0) (b t0) - m + c" using c by (simp add: T_def field_simps)
  from 1 e have "L (a T) (b T) \<le> m - c" by simp
  with low[OF T0] c show False by simp
qed

lemma crit_bn:
  assumes a: "Fa p q = 0" and b: "Fb p q = 0"
  shows "pev (bn_p pA pB) q = 0"
proof -
  from a have B: "pev pB q = p * pev pA q" by (simp add: Fa_def)
  from b have D: "2 * p * pev (pder pB) q - p\<^sup>2 * pev (pder pA) q = 0" by (simp add: Fb_def)
  have "pev (bn_p pA pB) q
      = - (pev pA q)\<^sup>2 * (2 * p * pev (pder pB) q - p\<^sup>2 * pev (pder pA) q)"
    by (simp add: bn_p_def B power2_eq_square algebra_simps)
  with D show ?thesis by simp
qed

lemma free_sound:
  assumes "free_on d pA pB lo hi" "lo \<le> q" "q \<le> hi"
  shows "Fa p q \<noteq> 0 \<or> Fb p q \<noteq> 0"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have z: "Fa p q = 0" "Fb p q = 0" by simp_all
  have "pev (bn_p pA pB) q = 0" by (rule crit_bn[OF z])
  moreover from assms have "0 < pev (bn_p pA pB) q \<or> pev (bn_p pA pB) q < 0"
    using pos_on_sound[of d "bn_p pA pB" lo hi q] neg_on_sound[of d "bn_p pA pB" lo hi q]
    by (auto simp: free_on_def)
  ultimately show False by simp
qed

lemma gfree_q:
  assumes fr: "gfree d pA pB G lo hi" and st: "gstate G p q"
  shows "lo \<le> q \<and> q \<le> hi"
proof -
  from st obtain s where s: "0 \<le> s" "s \<le> 1" "gcx G p q = gx0 G + gw G * s"
    "pev (glo G) s \<le> gcy G p q" "gcy G p q \<le> pev (gup G) s" by (auto simp: gstate_def)
  show ?thesis
  proof (cases "gxb G")
    case True
    with fr have e: "lo \<le> gx0 G" "gx0 G \<le> hi" "lo \<le> gx0 G + gw G" "gx0 G + gw G \<le> hi"
      by (simp_all add: gfree_def)
    have q: "q = (1 - s) * gx0 G + s * (gx0 G + gw G)" using s(3) True by (simp add: gcx_def algebra_simps)
    have "0 \<le> (1 - s) * (gx0 G - lo) + s * (gx0 G + gw G - lo)"
      by (intro add_nonneg_nonneg mult_nonneg_nonneg) (use s e in auto)
    moreover have "0 \<le> (1 - s) * (hi - gx0 G) + s * (hi - (gx0 G + gw G))"
      by (intro add_nonneg_nonneg mult_nonneg_nonneg) (use s e in auto)
    ultimately show ?thesis unfolding q by (simp add: algebra_simps)
  next
    case False
    with fr have "pos01 d (psub (glo G) [lo])" "pos01 d (psub [hi] (gup G))" by (simp_all add: gfree_def)
    from pos01_sound[OF this(1) s(1,2)] pos01_sound[OF this(2) s(1,2)] s(4,5) False
    show ?thesis by (simp add: gcy_def)
  qed
qed

lemma gfree_sound:
  assumes fr: "gfree d pA pB G lo hi" and st: "gstate G p q"
  shows "Fa p q \<noteq> 0 \<or> Fb p q \<noteq> 0"
proof -
  from fr have f: "free_on d pA pB lo hi" by (simp add: gfree_def)
  from gfree_q[OF fr st] show ?thesis using free_sound[OF f] by simp
qed

text \<open>
  On a cell free of critical points $|F|^2$ has a positive lower bound and the
  loss a lower bound. With $R = pAA'/2 - AB' + A'B/2$ one has
  $B\,N = -A^2 F_b + F_a R$, so a bound of $|B\,N|$ from below on the interval
  of $b$, and bounds of the polynomials from above, give one for $|F_a| + |F_b|$.
\<close>

lemma gcell_bounds:
  assumes fr: "gfree d pA pB G lo hi"
  shows "\<exists>c m. 0 < c \<and> (\<forall>p q. gstate G p q \<longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m \<le> L p q)"
proof -
  from fr have f: "free_on d pA pB lo hi" by (simp add: gfree_def)
  then have lh: "lo \<le> hi" by (auto simp: free_on_def pos_on_def neg_on_def)
  have bnz: "pev (bn_p pA pB) x \<noteq> 0" if "lo \<le> x" "x \<le> hi" for x
    using f pos_on_sound[of d "bn_p pA pB" lo hi x] neg_on_sound[of d "bn_p pA pB" lo hi x] that
    by (auto simp: free_on_def)
  from poly_low[OF lh bnz] obtain \<beta> where \<beta>: "0 < \<beta>"
    "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> \<beta> \<le> \<bar>pev (bn_p pA pB) x\<bar>" by blast
  from poly_bound[OF lh, of pA] obtain MA where MA: "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> \<bar>pev pA x\<bar> \<le> MA" by blast
  from poly_bound[OF lh, of pB] obtain MB where MB: "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> \<bar>pev pB x\<bar> \<le> MB" by blast
  from poly_bound[OF lh, of "pder pA"] obtain MA' where
    MA': "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> \<bar>pev (pder pA) x\<bar> \<le> MA'" by blast
  from poly_bound[OF lh, of "pder pB"] obtain MB' where
    MB': "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> \<bar>pev (pder pB) x\<bar> \<le> MB'" by blast
  from poly_bound[OF zero_le_one, of "gup G"] obtain MU where
    MU: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> \<bar>pev (gup G) s\<bar> \<le> MU" by blast
  from poly_bound[OF zero_le_one, of "glo G"] obtain MLo where
    MLo: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> \<bar>pev (glo G) s\<bar> \<le> MLo" by blast
  from poly_bound[OF zero_le_one, of "[gx0 G, gw G]"] obtain MX where
    MX: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> \<bar>pev [gx0 G, gw G] s\<bar> \<le> MX" by blast
  have nn: "0 \<le> MU" "0 \<le> MLo" "0 \<le> MX"
    using MU[OF order_refl zero_le_one] MLo[OF order_refl zero_le_one] MX[OF order_refl zero_le_one]
    by linarith+
  have nA: "0 \<le> MA" "0 \<le> MB" "0 \<le> MA'" "0 \<le> MB'"
    using MA[OF order_refl lh] MB[OF order_refl lh] MA'[OF order_refl lh] MB'[OF order_refl lh]
    by linarith+
  define P where "P = MU + MLo + MX"
  define KR where "KR = P * MA * MA' / 2 + MA * MB' + MA' * MB / 2"
  define K where "K = MA * MA + KR + 1"
  define \<delta> where "\<delta> = \<beta> / (2 * K)"
  have nP: "0 \<le> P" using nn by (simp add: P_def)
  have nKR: "0 \<le> KR" unfolding KR_def using nP nA by (intro add_nonneg_nonneg) simp_all
  have KRK: "KR \<le> K" and MAK: "MA * MA \<le> K" and Kpos: "0 < K"
    unfolding K_def using nKR zero_le_square[of MA] by linarith+
  have \<delta>pos: "0 < \<delta>" using \<beta>(1) Kpos by (simp add: \<delta>_def)
  show ?thesis
  proof (rule exI[of _ "\<delta>\<^sup>2"], rule exI[of _ "C - 2 * P * MB - P * P * MA"], intro conjI allI impI)
    show "0 < \<delta>\<^sup>2" using \<delta>pos by simp
  next
    fix p q assume st: "gstate G p q"
    from gfree_q[OF fr st] have q: "lo \<le> q" "q \<le> hi" by simp_all
    from st obtain s where s: "0 \<le> s" "s \<le> 1" "gcx G p q = gx0 G + gw G * s"
      "pev (glo G) s \<le> gcy G p q" "gcy G p q \<le> pev (gup G) s" by (auto simp: gstate_def)
    have p: "\<bar>p\<bar> \<le> P"
    proof (cases "gxb G")
      case True
      with s(4,5) have "pev (glo G) s \<le> p" "p \<le> pev (gup G) s" by (simp_all add: gcy_def)
      with MU[OF s(1,2)] MLo[OF s(1,2)] nn show ?thesis unfolding P_def by linarith
    next
      case False
      with s(3) have "p = pev [gx0 G, gw G] s" by (simp add: gcx_def)
      with MX[OF s(1,2)] nn show ?thesis unfolding P_def by linarith
    qed
    let ?A = "pev pA q" and ?B = "pev pB q" and ?A' = "pev (pder pA) q" and ?B' = "pev (pder pB) q"
    note a = MA[OF q] and b = MB[OF q] and a' = MA'[OF q] and b' = MB'[OF q]
    have r1: "\<bar>p * ?A * ?A'\<bar> \<le> P * MA * MA'" by (rule abs_mult_le[OF abs_mult_le[OF p a] a'])
    have r2: "\<bar>?A * ?B'\<bar> \<le> MA * MB'" by (rule abs_mult_le[OF a b'])
    have r3: "\<bar>?A' * ?B\<bar> \<le> MA' * MB" by (rule abs_mult_le[OF a' b])
    define R where "R = p * ?A * ?A' / 2 - ?A * ?B' + ?A' * ?B / 2"
    have R: "\<bar>R\<bar> \<le> KR" unfolding R_def KR_def using r1 r2 r3 by linarith
    have id: "pev (bn_p pA pB) q = - (?A * ?A * Fb p q) + Fa p q * R"
      unfolding R_def by (simp add: bn_p_def Fa_def Fb_def power2_eq_square field_simps)
    have t1: "\<bar>?A * ?A * Fb p q\<bar> \<le> MA * MA * \<bar>Fb p q\<bar>"
      by (rule abs_mult_le[OF abs_mult_le[OF a a] order_refl])
    have t2: "\<bar>Fa p q * R\<bar> \<le> \<bar>Fa p q\<bar> * KR" by (rule abs_mult_le[OF order_refl R])
    have u1: "MA * MA * \<bar>Fb p q\<bar> \<le> K * \<bar>Fb p q\<bar>" by (rule mult_right_mono[OF MAK]) simp
    have u2: "\<bar>Fa p q\<bar> * KR \<le> \<bar>Fa p q\<bar> * K" by (rule mult_left_mono[OF KRK]) simp
    have "\<beta> \<le> \<bar>pev (bn_p pA pB) q\<bar>" by (rule \<beta>(2)[OF q])
    also have "\<dots> \<le> MA * MA * \<bar>Fb p q\<bar> + \<bar>Fa p q\<bar> * KR" unfolding id using t1 t2 by linarith
    also have "\<dots> \<le> K * (\<bar>Fa p q\<bar> + \<bar>Fb p q\<bar>)" using u1 u2 by (simp add: algebra_simps)
    finally have S: "\<beta> \<le> K * (\<bar>Fa p q\<bar> + \<bar>Fb p q\<bar>)" .
    have "\<beta> / K \<le> \<bar>Fa p q\<bar> + \<bar>Fb p q\<bar>" using S Kpos by (simp add: pos_divide_le_eq mult.commute)
    moreover have "2 * \<delta> = \<beta> / K" using Kpos by (simp add: \<delta>_def)
    ultimately consider "\<delta> \<le> \<bar>Fa p q\<bar>" | "\<delta> \<le> \<bar>Fb p q\<bar>" by linarith
    then show "\<delta>\<^sup>2 \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2"
    proof cases
      case 1
      then have "\<bar>\<delta>\<bar> \<le> \<bar>Fa p q\<bar>" using \<delta>pos by simp
      then have "\<delta>\<^sup>2 \<le> (Fa p q)\<^sup>2" by (simp only: abs_le_square_iff)
      then show ?thesis using zero_le_power2[of "Fb p q"] by linarith
    next
      case 2
      then have "\<bar>\<delta>\<bar> \<le> \<bar>Fb p q\<bar>" using \<delta>pos by simp
      then have "\<delta>\<^sup>2 \<le> (Fb p q)\<^sup>2" by (simp only: abs_le_square_iff)
      then show ?thesis using zero_le_power2[of "Fa p q"] by linarith
    qed
    have l1: "\<bar>p * ?B\<bar> \<le> P * MB" by (rule abs_mult_le[OF p b])
    have l2: "\<bar>p * p * ?A\<bar> \<le> P * P * MA" by (rule abs_mult_le[OF abs_mult_le[OF p p] a])
    have "L p q = C - 2 * (p * ?B) + p * p * ?A" by (simp add: L_def power2_eq_square)
    with l1 l2 show "C - 2 * P * MB - P * P * MA \<le> L p q" by linarith
  qed
qed

lemma gchain_bounds:
  assumes "\<And>G. G \<in> set Gs \<Longrightarrow> \<exists>lo hi. gfree d pA pB G lo hi"
  shows "\<exists>c m. 0 < c \<and> (\<forall>G\<in>set Gs. \<forall>p q. gstate G p q
    \<longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m \<le> L p q)"
  using assms
proof (induction Gs)
  case Nil
  show ?case by (rule exI[of _ 1]) simp
next
  case (Cons G Gs)
  from Cons.prems[of G] obtain lo hi where "gfree d pA pB G lo hi" by auto
  from gcell_bounds[OF this] obtain c1 m1 where 1: "0 < c1"
    "\<And>p q. gstate G p q \<Longrightarrow> c1 \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m1 \<le> L p q" by blast
  have "\<exists>c m. 0 < c \<and> (\<forall>G\<in>set Gs. \<forall>p q. gstate G p q
      \<longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m \<le> L p q)"
    by (rule Cons.IH) (use Cons.prems in auto)
  then obtain c2 m2 where 2: "0 < c2"
    "\<And>G' p q. G' \<in> set Gs \<Longrightarrow> gstate G' p q \<Longrightarrow> c2 \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m2 \<le> L p q"
    by blast
  show ?case
  proof (rule exI[of _ "min c1 c2"], rule exI[of _ "min m1 m2"], intro conjI ballI allI impI)
    show "0 < min c1 c2" using 1(1) 2(1) by simp
  next
    fix G' p q assume G': "G' \<in> set (G # Gs)" and st: "gstate G' p q"
    from G' consider "G' = G" | "G' \<in> set Gs" by auto
    then have "min c1 c2 \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> min m1 m2 \<le> L p q"
    proof cases
      case 1
      with \<open>\<And>p q. gstate G p q \<Longrightarrow> c1 \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m1 \<le> L p q\<close>[of p q] st
      show ?thesis by auto
    next
      case 2
      from \<open>\<And>G' p q. G' \<in> set Gs \<Longrightarrow> gstate G' p q \<Longrightarrow> c2 \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m2 \<le> L p q\<close>[OF 2 st]
      show ?thesis by auto
    qed
    then show "min c1 c2 \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2" "min m1 m2 \<le> L p q" by simp_all
  qed
qed

text \<open>
  A chain of cells free of critical points: an orbit in its first cell passes
  the exit rung of its last. With \<open>gchain_sound\<close>, it is in the cells until then.
\<close>

theorem gchain_reach:
  assumes ok: "gchain_ok d pA pB Gs"
    and fr: "\<And>G. G \<in> set Gs \<Longrightarrow> \<exists>lo hi. gfree d pA pB G lo hi"
    and orb: "orbit_on {t0..} a b" and st: "gstate (hd Gs) (a t0) (b t0)"
  shows "\<exists>T\<ge>t0. gsg (last Gs) * (gx0 (last Gs) + gw (last Gs))
    < gsg (last Gs) * gcx (last Gs) (a T) (b T)"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have ex: "gsg (last Gs) * gcx (last Gs) (a \<tau>) (b \<tau>)
      \<le> gsg (last Gs) * (gx0 (last Gs) + gw (last Gs))" if "t0 \<le> \<tau>" for \<tau>
    using that by (auto simp: not_less)
  have inside: "\<exists>G\<in>set Gs. gstate G (a t) (b t)" if "t0 \<le> t" for t
  proof -
    have o: "orbit_on {t0..t} a b" by (rule orbit_on_subset[OF orb]) auto
    show ?thesis by (rule gchain_sound[OF ok o st _ that order_refl]) (rule ex)
  qed
  have "\<exists>c m. 0 < c \<and> (\<forall>G\<in>set Gs. \<forall>p q. gstate G p q
      \<longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m \<le> L p q)"
    by (rule gchain_bounds) (rule fr)
  then obtain c m where c: "0 < c"
    and bd: "\<And>G p q. G \<in> set Gs \<Longrightarrow> gstate G p q \<Longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m \<le> L p q"
    by blast
  show False
  proof (rule no_stay[OF orb c])
    fix t assume "t0 \<le> t"
    from inside[OF this] obtain G where "G \<in> set Gs" "gstate G (a t) (b t)" by blast
    from bd[OF this]
    show "c \<le> (Fa (a t) (b t))\<^sup>2 + (Fb (a t) (b t))\<^sup>2" "m \<le> L (a t) (b t)" by simp_all
  qed
qed

theorem gfree_reach:
  assumes ok: "gchain_free d pA pB cs" and orb: "orbit_on {t0..} a b"
    and st: "gstate (fst (hd cs)) (a t0) (b t0)"
  shows "\<exists>T\<ge>t0. gsg (fst (last cs)) * (gx0 (fst (last cs)) + gw (fst (last cs)))
    < gsg (fst (last cs)) * gcx (fst (last cs)) (a T) (b T)"
proof -
  from ok have ch: "gchain_ok d pA pB (map fst cs)"
    and fa: "list_all (\<lambda>(G, lo, hi). gfree d pA pB G lo hi) cs" by (simp_all add: gchain_free_def)
  from ch have ne: "cs \<noteq> []" by auto
  have fr: "\<exists>lo hi. gfree d pA pB G lo hi" if "G \<in> set (map fst cs)" for G
    using that fa by (fastforce simp: list_all_iff)
  from gchain_reach[OF ch fr orb] st ne show ?thesis by (simp add: hd_map last_map)
qed


section \<open>Reaching the bottom of a ladder of fan pieces\<close>

text \<open>
  On a box with \<open>travel_ok\<close> the travel component of $F$ is bounded away from
  zero: it is affine in $a$ (or $a$ times an affine function), so the bounds at
  the two ends of the $a$-interval, each over the $b$-interval, bound it on the
  box.
\<close>

lemma travel_bound:
  assumes ok: "travel_ok d pA pB la sg X"
  shows "\<exists>c>0. \<forall>p q. alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X
    \<longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2"
proof -
  from ok have sgc: "sg = 1 \<or> sg = - 1" by (simp add: travel_ok_def)
  have "\<exists>\<kappa>>0. \<forall>p q. alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X
      \<longrightarrow> \<kappa> \<le> sg * Ftrv la p q"
  proof (cases la)
    case False
    from ok False have k0: "pos_on d (smul sg (psub pB (smul (alo X) pA))) (blo X) (bhi X)"
      and k1: "pos_on d (smul sg (psub pB (smul (ahi X) pA))) (blo X) (bhi X)"
      by (simp_all add: travel_ok_def)
    from pos_on_low[OF k0] obtain \<beta>0 where b0: "0 < \<beta>0"
      "\<And>x. blo X \<le> x \<Longrightarrow> x \<le> bhi X \<Longrightarrow> \<beta>0 \<le> pev (smul sg (psub pB (smul (alo X) pA))) x" by blast
    from pos_on_low[OF k1] obtain \<beta>1 where b1: "0 < \<beta>1"
      "\<And>x. blo X \<le> x \<Longrightarrow> x \<le> bhi X \<Longrightarrow> \<beta>1 \<le> pev (smul sg (psub pB (smul (ahi X) pA))) x" by blast
    define \<beta> where "\<beta> = min \<beta>0 \<beta>1"
    have \<beta>pos: "0 < \<beta>" using b0(1) b1(1) by (simp add: \<beta>_def)
    show ?thesis
    proof (rule exI[of _ \<beta>], intro conjI allI impI)
      show "0 < \<beta>" by fact
    next
      fix p q assume bx: "alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X"
      have e0: "\<beta> \<le> sg * pev pB q - alo X * (sg * pev pA q)"
        using b0(2)[of q] bx by (simp add: \<beta>_def algebra_simps)
      have e1: "\<beta> \<le> sg * pev pB q - ahi X * (sg * pev pA q)"
        using b1(2)[of q] bx by (simp add: \<beta>_def algebra_simps)
      have "\<beta> \<le> sg * pev pB q - p * (sg * pev pA q)"
        by (rule between_ge[OF _ _ e0 e1]) (use bx in auto)
      then have "\<beta> \<le> sg * Fa p q" using \<beta>pos by (simp add: Fa_def algebra_simps)
      then show "\<beta> \<le> sg * Ftrv la p q" using False by (simp add: Ftrv_def)
    qed
  next
    case True
    from ok True consider
      (pos) "0 < alo X"
        "pos_on d (smul sg (psub (smul 2 (pder pB)) (smul (alo X) (pder pA)))) (blo X) (bhi X)"
        "pos_on d (smul sg (psub (smul 2 (pder pB)) (smul (ahi X) (pder pA)))) (blo X) (bhi X)"
      | (neg) "ahi X < 0"
        "pos_on d (smul (- sg) (psub (smul 2 (pder pB)) (smul (alo X) (pder pA)))) (blo X) (bhi X)"
        "pos_on d (smul (- sg) (psub (smul 2 (pder pB)) (smul (ahi X) (pder pA)))) (blo X) (bhi X)"
      by (auto simp: travel_ok_def)
    then show ?thesis
    proof cases
      case pos
      from pos_on_low[OF pos(2)] obtain \<beta>0 where b0: "0 < \<beta>0" "\<And>x. blo X \<le> x \<Longrightarrow> x \<le> bhi X
        \<Longrightarrow> \<beta>0 \<le> pev (smul sg (psub (smul 2 (pder pB)) (smul (alo X) (pder pA)))) x" by blast
      from pos_on_low[OF pos(3)] obtain \<beta>1 where b1: "0 < \<beta>1" "\<And>x. blo X \<le> x \<Longrightarrow> x \<le> bhi X
        \<Longrightarrow> \<beta>1 \<le> pev (smul sg (psub (smul 2 (pder pB)) (smul (ahi X) (pder pA)))) x" by blast
      define \<beta> where "\<beta> = min \<beta>0 \<beta>1"
      have \<beta>pos: "0 < \<beta>" using b0(1) b1(1) by (simp add: \<beta>_def)
      show ?thesis
      proof (rule exI[of _ "alo X * \<beta>"], intro conjI allI impI)
        show "0 < alo X * \<beta>" using pos(1) \<beta>pos by simp
      next
        fix p q assume bx: "alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X"
        define G where "G = sg * (2 * pev (pder pB) q) - p * (sg * pev (pder pA) q)"
        have e0: "\<beta> \<le> sg * (2 * pev (pder pB) q) - alo X * (sg * pev (pder pA) q)"
          using b0(2)[of q] bx by (simp add: \<beta>_def algebra_simps)
        have e1: "\<beta> \<le> sg * (2 * pev (pder pB) q) - ahi X * (sg * pev (pder pA) q)"
          using b1(2)[of q] bx by (simp add: \<beta>_def algebra_simps)
        have g: "\<beta> \<le> G" unfolding G_def by (rule between_ge[OF _ _ e0 e1]) (use bx in auto)
        have "alo X * \<beta> \<le> p * G" by (rule mult_mono) (use bx g pos(1) \<beta>pos in auto)
        moreover have "sg * Fb p q = p * G" by (simp add: Fb_def G_def power2_eq_square algebra_simps)
        ultimately show "alo X * \<beta> \<le> sg * Ftrv la p q" using True by (simp add: Ftrv_def)
      qed
    next
      case neg
      from pos_on_low[OF neg(2)] obtain \<beta>0 where b0: "0 < \<beta>0" "\<And>x. blo X \<le> x \<Longrightarrow> x \<le> bhi X
        \<Longrightarrow> \<beta>0 \<le> pev (smul (- sg) (psub (smul 2 (pder pB)) (smul (alo X) (pder pA)))) x" by blast
      from pos_on_low[OF neg(3)] obtain \<beta>1 where b1: "0 < \<beta>1" "\<And>x. blo X \<le> x \<Longrightarrow> x \<le> bhi X
        \<Longrightarrow> \<beta>1 \<le> pev (smul (- sg) (psub (smul 2 (pder pB)) (smul (ahi X) (pder pA)))) x" by blast
      define \<beta> where "\<beta> = min \<beta>0 \<beta>1"
      have \<beta>pos: "0 < \<beta>" using b0(1) b1(1) by (simp add: \<beta>_def)
      show ?thesis
      proof (rule exI[of _ "- ahi X * \<beta>"], intro conjI allI impI)
        show "0 < - ahi X * \<beta>" using neg(1) \<beta>pos by (simp add: mult_neg_pos)
      next
        fix p q assume bx: "alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X"
        define G where "G = - sg * (2 * pev (pder pB) q) - p * (- sg * pev (pder pA) q)"
        have e0: "\<beta> \<le> - sg * (2 * pev (pder pB) q) - alo X * (- sg * pev (pder pA) q)"
          using b0(2)[of q] bx by (simp add: \<beta>_def algebra_simps)
        have e1: "\<beta> \<le> - sg * (2 * pev (pder pB) q) - ahi X * (- sg * pev (pder pA) q)"
          using b1(2)[of q] bx by (simp add: \<beta>_def algebra_simps)
        have g: "\<beta> \<le> G" unfolding G_def by (rule between_ge[OF _ _ e0 e1]) (use bx in auto)
        have "- ahi X * \<beta> \<le> - p * G" by (rule mult_mono) (use bx g neg(1) \<beta>pos in auto)
        moreover have "sg * Fb p q = - p * G" by (simp add: Fb_def G_def power2_eq_square algebra_simps)
        ultimately show "- ahi X * \<beta> \<le> sg * Ftrv la p q" using True by (simp add: Ftrv_def)
      qed
    qed
  qed
  then obtain \<kappa> where \<kappa>: "0 < \<kappa>" "\<And>p q. alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X
    \<Longrightarrow> \<kappa> \<le> sg * Ftrv la p q" by blast
  show ?thesis
  proof (rule exI[of _ "\<kappa>\<^sup>2"], intro conjI allI impI)
    show "0 < \<kappa>\<^sup>2" using \<kappa>(1) by simp
  next
    fix p q assume bx: "alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X"
    from \<kappa>(2)[OF bx] show "\<kappa>\<^sup>2 \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2"
    proof (cases la)
      case True
      assume "\<kappa> \<le> sg * Ftrv la p q"
      with True have "\<kappa> \<le> sg * Fb p q" by (simp add: Ftrv_def)
      from sq_bound[OF sgc \<kappa>(1) this, of "Fa p q"] show ?thesis by (simp add: add.commute)
    next
      case False
      assume "\<kappa> \<le> sg * Ftrv la p q"
      with False have "\<kappa> \<le> sg * Fa p q" by (simp add: Ftrv_def)
      from sq_bound[OF sgc \<kappa>(1) this, of "Fb p q"] show ?thesis .
    qed
  qed
qed

lemma run_all_ok:
  "run_ok d pA pB C la sg cs \<Longrightarrow> c \<in> set cs \<Longrightarrow> band_ok d pA pB C la sg (fst c) (snd c)"
proof (induction cs)
  case Nil
  then show ?case by simp
next
  case (Cons x cs)
  note IH = Cons.IH and pr = Cons.prems
  obtain X B where x: "x = (X, B)" by (cases x)
  show ?case
  proof (cases cs)
    case Nil
    then show ?thesis using pr x by auto
  next
    case (Cons y ys)
    obtain X2 B2 where y: "y = (X2, B2)" by (cases y)
    from pr(1) x Cons y have b: "band_ok d pA pB C la sg X B" and r: "run_ok d pA pB C la sg cs"
      by simp_all
    from pr(2) consider "c = x" | "c \<in> set cs" by auto
    then show ?thesis using b x IH[OF r] by cases auto
  qed
qed

lemma ladder_all_ok:
  "ladder_ok d pA pB C rs \<Longrightarrow> r \<in> set rs \<Longrightarrow> run_ok d pA pB C (rla r) (rsg r) (rcs r)"
proof (induction rs)
  case Nil
  then show ?case by simp
next
  case (Cons x rs)
  note IH = Cons.IH and pr = Cons.prems
  show ?case
  proof (cases rs)
    case Nil
    then show ?thesis using pr by auto
  next
    case (Cons y ys)
    from pr(1) Cons have b: "run_ok d pA pB C (rla x) (rsg x) (rcs x)"
      and l: "ladder_ok d pA pB C rs" by simp_all
    from pr(2) consider "r = x" | "r \<in> set rs" by auto
    then show ?thesis using b IH[OF l] by cases auto
  qed
qed

lemma ladder_bounds:
  assumes ok: "ladder_ok d pA pB C rs"
  shows "\<exists>c>0. \<forall>r\<in>set rs. \<forall>cb\<in>set (rcs r). \<forall>p q.
    alo (fst cb) \<le> p \<and> p \<le> ahi (fst cb) \<and> blo (fst cb) \<le> q \<and> q \<le> bhi (fst cb)
    \<longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2"
proof -
  define P where "P = (\<lambda>X c. \<forall>p q. alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X
    \<longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2)"
  define xs where "xs = concat (map (\<lambda>r. map fst (rcs r)) rs)"
  have "\<exists>c>0. \<forall>X\<in>set xs. P X c"
  proof (rule pos_min_list)
    fix X assume "X \<in> set xs"
    then obtain r cb where r: "r \<in> set rs" and cb: "cb \<in> set (rcs r)" and X: "X = fst cb"
      by (auto simp: xs_def)
    from run_all_ok[OF ladder_all_ok[OF ok r] cb]
    have "travel_ok d pA pB (rla r) (rsg r) X" by (simp add: band_ok_def X)
    from travel_bound[OF this] show "\<exists>c>0. P X c" by (simp add: P_def)
  next
    fix X c c' assume "P X c" "0 < c'" "c' \<le> (c::real)"
    then show "P X c'" unfolding P_def by (meson order_trans)
  qed
  then obtain c where c: "0 < c" "\<forall>X\<in>set xs. P X c" by blast
  show ?thesis
  proof (rule exI[of _ c], intro conjI ballI allI impI)
    show "0 < c" by fact
  next
    fix r cb p q assume "r \<in> set rs" "cb \<in> set (rcs r)"
      and bx: "alo (fst cb) \<le> p \<and> p \<le> ahi (fst cb) \<and> blo (fst cb) \<le> q \<and> q \<le> bhi (fst cb)"
    then have "fst cb \<in> set xs" by (force simp: xs_def)
    with c(2) bx show "c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2" by (auto simp: P_def)
  qed
qed

text \<open>
  A ladder of fan pieces: an orbit in the state of its first band goes below
  the bottom level of its last. With \<open>ladder_sound\<close>, it is between the walls,
  in the boxes, until then.
\<close>

theorem ladder_reach:
  assumes ok: "ladder_ok d pA pB C rs" and orb: "orbit_on {t0..} a b"
    and st: "state (rla (hd rs)) (fst (hd (rcs (hd rs)))) (snd (hd (rcs (hd rs)))) (a t0) (b t0)"
  shows "\<exists>T\<ge>t0. L (a T) (b T) < bot (snd (last (rcs (last rs))))"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then have lv: "bot (snd (last (rcs (last rs)))) \<le> L (a t) (b t)" if "t0 \<le> t" for t
    using that by (auto simp: not_less)
  from ladder_bounds[OF ok] obtain c where c: "0 < c"
    and bd: "\<And>r cb p q. r \<in> set rs \<Longrightarrow> cb \<in> set (rcs r) \<Longrightarrow>
      alo (fst cb) \<le> p \<and> p \<le> ahi (fst cb) \<and> blo (fst cb) \<le> q \<and> q \<le> bhi (fst cb)
      \<Longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2" by blast
  show False
  proof (rule no_stay[OF orb c])
    fix t assume t: "t0 \<le> t"
    have o: "orbit_on {t0..t} a b" by (rule orbit_on_subset[OF orb]) auto
    from ladder_sound[OF ok o st t order_refl lv[OF t]] obtain r cb where r: "r \<in> set rs"
      "cb \<in> set (rcs r)" and s: "state (rla r) (fst cb) (snd cb) (a t) (b t)" by blast
    from s have "alo (fst cb) \<le> a t \<and> a t \<le> ahi (fst cb) \<and> blo (fst cb) \<le> b t \<and> b t \<le> bhi (fst cb)"
      by (simp add: state_def)
    from bd[OF r this] show "c \<le> (Fa (a t) (b t))\<^sup>2 + (Fb (a t) (b t))\<^sup>2" .
    show "bot (snd (last (rcs (last rs)))) \<le> L (a t) (b t)" by (rule lv[OF t])
  qed
qed


section \<open>Entering a chain of graph cells through an edge\<close>

lemma gedge_sound:
  assumes ok: "gedge d G p0 q0 p1 q1" and r: "0 \<le> r" "r \<le> 1"
  shows "gstate G (p0 + r * (p1 - p0)) (q0 + r * (q1 - q0))"
proof -
  define x0 where "x0 = (if gxb G then q0 else p0)"
  define x1 where "x1 = (if gxb G then q1 else p1)"
  define y0 where "y0 = (if gxb G then p0 else q0)"
  define y1 where "y1 = (if gxb G then p1 else q1)"
  define s0 where "s0 = (x0 - gx0 G) / gw G"
  define s1 where "s1 = (x1 - gx0 G) / gw G"
  from ok have w: "gw G \<noteq> 0" and e: "0 \<le> s0" "s0 \<le> 1" "0 \<le> s1" "s1 \<le> 1"
    and U: "pos01 d (psub (pcomp (gup G) [s0, s1 - s0]) [y0, y1 - y0])"
    and Lw: "pos01 d (psub [y0, y1 - y0] (pcomp (glo G) [s0, s1 - s0]))"
    by (simp_all add: gedge_def Let_def x0_def x1_def y0_def y1_def s0_def s1_def)
  define s where "s = s0 + r * (s1 - s0)"
  have sc: "s = (1 - r) * s0 + r * s1" by (simp add: s_def algebra_simps)
  have s01: "0 \<le> s" "s \<le> 1"
  proof -
    show "0 \<le> s" unfolding sc by (intro add_nonneg_nonneg mult_nonneg_nonneg) (use r e in auto)
    show "s \<le> 1" unfolding sc by (rule convex_bound_le[OF e(2) e(4)]) (use r in auto)
  qed
  have xs: "x0 + r * (x1 - x0) = gx0 G + gw G * s"
    using w by (simp add: s_def s0_def s1_def field_simps)
  have up: "y0 + r * (y1 - y0) < pev (gup G) s" using pos01_sound[OF U r] by (simp add: s_def)
  have lo: "pev (glo G) s < y0 + r * (y1 - y0)" using pos01_sound[OF Lw r] by (simp add: s_def)
  show ?thesis unfolding gstate_def
    by (rule exI[of _ s])
      (use s01 xs up lo in \<open>cases "gxb G"; simp add: gcx_def gcy_def x0_def x1_def y0_def y1_def\<close>)
qed

text \<open>
  A chain of cells free of critical points, entered through an edge: an orbit
  that is on the edge at some time passes the exit rung of the last cell.
\<close>

theorem gedge_reach:
  assumes ok: "gchain_free d pA pB cs" and ed: "gedge d (fst (hd cs)) p0 q0 p1 q1"
    and orb: "orbit_on {t0..} a b" and r: "0 \<le> r" "r \<le> 1"
    and on: "a t0 = p0 + r * (p1 - p0)" "b t0 = q0 + r * (q1 - q0)"
  shows "\<exists>T\<ge>t0. gsg (fst (last cs)) * (gx0 (fst (last cs)) + gw (fst (last cs)))
    < gsg (fst (last cs)) * gcx (fst (last cs)) (a T) (b T)"
  by (rule gfree_reach[OF ok orb]) (simp add: on gedge_sound[OF ed r])

end

end
