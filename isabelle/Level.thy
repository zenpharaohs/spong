(*  spong: the level cell -- an orbit of the descent flow between two walls,
    compared with them level by level.  Complex_Main only.  *)

theory Level
  imports Fence
begin

text \<open>
  A fan cell of a ladder lies between two walls and two level curves of the
  loss. Its rungs need no test, but they have to exist: the level curves
  between the two levels must run from one wall to the other. In a box on which
  one component of the field keeps its sign they do, the loss and the other
  coordinate are coordinates on the box, and each wall is a graph over the
  level. The orbit is then compared with the walls at equal level; that is
  Gronwall's comparison with the loss as the independent variable.
\<close>

section \<open>The field and the two charts\<close>

context planar_field
begin

definition Fa :: "real \<Rightarrow> real \<Rightarrow> real"
  where "Fa p q = 2 * B q - 2 * p * A q"

definition Fb :: "real \<Rightarrow> real \<Rightarrow> real"
  where "Fb p q = 2 * p * B' q - p\<^sup>2 * A' q"

text \<open>The lateral coordinate of a chart, and the component of the field along it.\<close>

definition lat :: "bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
  where "lat la p q = (if la then p else q)"

definition Flat :: "bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
  where "Flat la p q = (if la then Fa p q else Fb p q)"

text \<open>The component along the other coordinate, the one the branch travels in.\<close>

definition Ftrv :: "bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
  where "Ftrv la p q = (if la then Fb p q else Fa p q)"

end

datatype side = Hi | Lo | West | East | South | North

lemma side_UNIV: "(UNIV :: side set) = {Hi, Lo, West, East, South, North}"
  by (auto intro: side.exhaust)

section \<open>The level cell\<close>

text \<open>
  The walls are graphs \<open>x = xi (L)\<close> of the lateral coordinate over the level,
  between the levels \<open>c1\<close> and \<open>c0\<close>, inside the box
  \<open>[a_lo, a_hi] \<times> [b_lo, b_hi]\<close>. The set between them in that band does not
  touch the boundary of the box, and at a point of the box that lies on a wall
  the comparison function decreases. Then an orbit that is between the walls at
  a level at most \<open>c0\<close> is between them, inside the box, for as long as its
  level is at least \<open>c1\<close>.
\<close>

theorem (in descent) level_cell:
  fixes xi_lo xi_hi d_lo d_hi :: "real \<Rightarrow> real"
  assumes orb: "orbit_on {t0..T} a b"
    and dhi: "\<And>c. c1 \<le> c \<Longrightarrow> c \<le> c0 \<Longrightarrow> (xi_hi has_real_derivative d_hi c) (at c)"
    and dlo: "\<And>c. c1 \<le> c \<Longrightarrow> c \<le> c0 \<Longrightarrow> (xi_lo has_real_derivative d_lo c) (at c)"
    and top: "L (a t0) (b t0) \<le> c0" and bottom: "c1 \<le> L (a T) (b T)"
    and start: "xi_lo (L (a t0) (b t0)) \<le> lat la (a t0) (b t0)"
      "lat la (a t0) (b t0) \<le> xi_hi (L (a t0) (b t0))"
      "a_lo \<le> a t0" "a t0 \<le> a_hi" "b_lo \<le> b t0" "b t0 \<le> b_hi"
    and clear: "\<And>p q. a_lo \<le> p \<Longrightarrow> p \<le> a_hi \<Longrightarrow> b_lo \<le> q \<Longrightarrow> q \<le> b_hi
        \<Longrightarrow> c1 \<le> L p q \<Longrightarrow> L p q \<le> c0
        \<Longrightarrow> xi_lo (L p q) \<le> lat la p q \<Longrightarrow> lat la p q \<le> xi_hi (L p q)
        \<Longrightarrow> a_lo < p \<and> p < a_hi \<and> b_lo < q \<and> q < b_hi"
    and in_hi: "\<And>p q. a_lo \<le> p \<Longrightarrow> p \<le> a_hi \<Longrightarrow> b_lo \<le> q \<Longrightarrow> q \<le> b_hi
        \<Longrightarrow> c1 \<le> L p q \<Longrightarrow> L p q \<le> c0 \<Longrightarrow> lat la p q = xi_hi (L p q)
        \<Longrightarrow> Flat la p q + d_hi (L p q) * ((Fa p q)\<^sup>2 + (Fb p q)\<^sup>2) < 0"
    and in_lo: "\<And>p q. a_lo \<le> p \<Longrightarrow> p \<le> a_hi \<Longrightarrow> b_lo \<le> q \<Longrightarrow> q \<le> b_hi
        \<Longrightarrow> c1 \<le> L p q \<Longrightarrow> L p q \<le> c0 \<Longrightarrow> lat la p q = xi_lo (L p q)
        \<Longrightarrow> 0 < Flat la p q + d_lo (L p q) * ((Fa p q)\<^sup>2 + (Fb p q)\<^sup>2)"
    and t: "t0 \<le> t" "t \<le> T"
  shows "xi_lo (L (a t) (b t)) \<le> lat la (a t) (b t) \<and> lat la (a t) (b t) \<le> xi_hi (L (a t) (b t))
      \<and> a_lo < a t \<and> a t < a_hi \<and> b_lo < b t \<and> b t < b_hi"
proof -
  define l where "l s = L (a s) (b s)" for s
  define D where "D s = - (Fa (a s) (b s))\<^sup>2 - (Fb (a s) (b s))\<^sup>2" for s
  define x where "x s = lat la (a s) (b s)" for s
  have da: "(a has_real_derivative Fa (a s) (b s)) (at s)"
    and db: "(b has_real_derivative Fb (a s) (b s)) (at s)" if "t0 \<le> s" "s \<le> T" for s
    using orb that by (auto simp: orbit_on_def Fa_def Fb_def)
  have dl: "(l has_real_derivative D s) (at s)" if "t0 \<le> s" "s \<le> T" for s
  proof -
    have "s \<in> {t0..T}" using that by simp
    from dissipation[OF orb this] show ?thesis
      unfolding l_def D_def Fa_def Fb_def by simp
  qed
  have dx: "(x has_real_derivative Flat la (a s) (b s)) (at s)" if "t0 \<le> s" "s \<le> T" for s
  proof (cases la)
    case True
    then have "x = a" by (auto simp: x_def lat_def)
    then show ?thesis using da[OF that] True by (simp add: Flat_def)
  next
    case False
    then have "x = b" by (auto simp: x_def lat_def)
    then show ?thesis using db[OF that] False by (simp add: Flat_def)
  qed
  have band: "c1 \<le> l s \<and> l s \<le> c0" if "t0 \<le> s" "s \<le> T" for s
  proof -
    have "l s \<le> l t0" unfolding l_def by (rule loss_antimono[OF orb]) (use that in auto)
    moreover have "l T \<le> l s" unfolding l_def by (rule loss_antimono[OF orb]) (use that in auto)
    ultimately show ?thesis using top bottom by (simp add: l_def)
  qed
  define \<phi> :: "side \<Rightarrow> real \<Rightarrow> real" where "\<phi> j s =
    (case j of Hi \<Rightarrow> x s - xi_hi (l s) | Lo \<Rightarrow> xi_lo (l s) - x s
      | West \<Rightarrow> a_lo - a s | East \<Rightarrow> a s - a_hi
      | South \<Rightarrow> b_lo - b s | North \<Rightarrow> b s - b_hi)" for j s
  define \<phi>' :: "side \<Rightarrow> real \<Rightarrow> real" where "\<phi>' j s =
    (case j of Hi \<Rightarrow> Flat la (a s) (b s) - d_hi (l s) * D s
      | Lo \<Rightarrow> d_lo (l s) * D s - Flat la (a s) (b s)
      | West \<Rightarrow> 0 - Fa (a s) (b s) | East \<Rightarrow> Fa (a s) (b s) - 0
      | South \<Rightarrow> 0 - Fb (a s) (b s) | North \<Rightarrow> Fb (a s) (b s) - 0)" for j s
  have \<phi>_fun: "\<phi> Hi = (\<lambda>s. x s - xi_hi (l s))" "\<phi> Lo = (\<lambda>s. xi_lo (l s) - x s)"
    "\<phi> West = (\<lambda>s. a_lo - a s)" "\<phi> East = (\<lambda>s. a s - a_hi)"
    "\<phi> South = (\<lambda>s. b_lo - b s)" "\<phi> North = (\<lambda>s. b s - b_hi)"
    by (auto simp: \<phi>_def fun_eq_iff)
  have inside: "c1 \<le> l s \<and> l s \<le> c0 \<and> xi_lo (l s) \<le> x s \<and> x s \<le> xi_hi (l s)
      \<and> a_lo < a s \<and> a s < a_hi \<and> b_lo < b s \<and> b s < b_hi"
    if s: "t0 \<le> s" "s \<le> T" and all: "\<And>k. \<phi> k s \<le> 0" for s
  proof -
    have h: "x s \<le> xi_hi (l s)" using all[of Hi] by (simp add: \<phi>_def)
    have lo: "xi_lo (l s) \<le> x s" using all[of Lo] by (simp add: \<phi>_def)
    have w: "a_lo \<le> a s" using all[of West] by (simp add: \<phi>_def)
    have e: "a s \<le> a_hi" using all[of East] by (simp add: \<phi>_def)
    have so: "b_lo \<le> b s" using all[of South] by (simp add: \<phi>_def)
    have n: "b s \<le> b_hi" using all[of North] by (simp add: \<phi>_def)
    from band[OF s] have b1: "c1 \<le> L (a s) (b s)" and b0: "L (a s) (b s) \<le> c0"
      by (simp_all add: l_def)
    from clear[OF w e so n b1 b0] lo h band[OF s] show ?thesis
      by (simp add: l_def x_def)
  qed
  have all: "\<phi> j s \<le> 0" if "t0 \<le> s" "s \<le> T" for j s
  proof (rule barriers[where \<phi> = \<phi> and \<phi>' = \<phi>' and J = UNIV and ?t0.0 = t0 and T = T])
    show "finite (UNIV :: side set)" by (simp add: side_UNIV)
    show "j \<in> UNIV" by simp
    show "t0 \<le> s" "s \<le> T" by fact+
  next
    fix k u assume u: "t0 \<le> u" "u \<le> T"
    from band[OF u] have bu: "c1 \<le> l u" "l u \<le> c0" by simp_all
    show "(\<phi> k has_real_derivative \<phi>' k u) (at u)"
    proof (cases k)
      case Hi
      have "((\<lambda>s. x s - xi_hi (l s)) has_real_derivative
          Flat la (a u) (b u) - d_hi (l u) * D u) (at u)"
        by (rule DERIV_diff[OF dx[OF u] DERIV_chain2[OF dhi[OF bu] dl[OF u]]])
      then show ?thesis using Hi by (simp add: \<phi>_fun \<phi>'_def)
    next
      case Lo
      have "((\<lambda>s. xi_lo (l s) - x s) has_real_derivative
          d_lo (l u) * D u - Flat la (a u) (b u)) (at u)"
        by (rule DERIV_diff[OF DERIV_chain2[OF dlo[OF bu] dl[OF u]] dx[OF u]])
      then show ?thesis using Lo by (simp add: \<phi>_fun \<phi>'_def)
    next
      case West
      have "((\<lambda>s. a_lo - a s) has_real_derivative 0 - Fa (a u) (b u)) (at u)"
        by (rule DERIV_diff[OF DERIV_const da[OF u]])
      then show ?thesis using West by (simp add: \<phi>_fun \<phi>'_def)
    next
      case East
      have "((\<lambda>s. a s - a_hi) has_real_derivative Fa (a u) (b u) - 0) (at u)"
        by (rule DERIV_diff[OF da[OF u] DERIV_const])
      then show ?thesis using East by (simp add: \<phi>_fun \<phi>'_def)
    next
      case South
      have "((\<lambda>s. b_lo - b s) has_real_derivative 0 - Fb (a u) (b u)) (at u)"
        by (rule DERIV_diff[OF DERIV_const db[OF u]])
      then show ?thesis using South by (simp add: \<phi>_fun \<phi>'_def)
    next
      case North
      have "((\<lambda>s. b s - b_hi) has_real_derivative Fb (a u) (b u) - 0) (at u)"
        by (rule DERIV_diff[OF db[OF u] DERIV_const])
      then show ?thesis using North by (simp add: \<phi>_fun \<phi>'_def)
    qed
  next
    fix k assume "k \<in> (UNIV :: side set)"
    show "\<phi> k t0 \<le> 0"
      using start by (cases k) (simp_all add: \<phi>_def x_def l_def)
  next
    fix k u assume u: "t0 \<le> u" "u < T" and z: "\<phi> k u = 0"
      and le: "\<And>i. i \<in> (UNIV :: side set) \<Longrightarrow> \<phi> i u \<le> 0"
    have uT: "u \<le> T" using u by simp
    have ins: "c1 \<le> l u \<and> l u \<le> c0 \<and> xi_lo (l u) \<le> x u \<and> x u \<le> xi_hi (l u)
        \<and> a_lo < a u \<and> a u < a_hi \<and> b_lo < b u \<and> b u < b_hi"
      by (rule inside[OF u(1) uT]) (rule le, simp)
    show "\<phi>' k u < 0"
    proof (cases k)
      case Hi
      from z Hi have eq: "lat la (a u) (b u) = xi_hi (L (a u) (b u))"
        by (simp add: \<phi>_def x_def l_def)
      have "Flat la (a u) (b u) + d_hi (L (a u) (b u)) * ((Fa (a u) (b u))\<^sup>2 + (Fb (a u) (b u))\<^sup>2) < 0"
        by (rule in_hi) (use ins eq in \<open>simp_all add: l_def\<close>)
      then show ?thesis using Hi by (simp add: \<phi>'_def D_def l_def algebra_simps)
    next
      case Lo
      from z Lo have eq: "lat la (a u) (b u) = xi_lo (L (a u) (b u))"
        by (simp add: \<phi>_def x_def l_def)
      have "0 < Flat la (a u) (b u) + d_lo (L (a u) (b u)) * ((Fa (a u) (b u))\<^sup>2 + (Fb (a u) (b u))\<^sup>2)"
        by (rule in_lo) (use ins eq in \<open>simp_all add: l_def\<close>)
      then show ?thesis using Lo by (simp add: \<phi>'_def D_def l_def algebra_simps)
    next
      case West then show ?thesis using z ins by (simp add: \<phi>_def)
    next
      case East then show ?thesis using z ins by (simp add: \<phi>_def)
    next
      case South then show ?thesis using z ins by (simp add: \<phi>_def)
    next
      case North then show ?thesis using z ins by (simp add: \<phi>_def)
    qed
  qed
  have "c1 \<le> l t \<and> l t \<le> c0 \<and> xi_lo (l t) \<le> x t \<and> x t \<le> xi_hi (l t)
      \<and> a_lo < a t \<and> a t < a_hi \<and> b_lo < b t \<and> b t < b_hi"
    by (rule inside[OF t]) (rule all[OF t])
  then show ?thesis by (simp add: l_def x_def)
qed

section \<open>A wall as a graph over the level\<close>

text \<open>
  A function with negative derivative on $[0, 1]$, the derivative continuous at
  both ends, has a differentiable inverse on the image of $[0, 1]$, ends
  included: it is still decreasing a little beyond them.
\<close>

lemma level_graph:
  fixes l l' :: "real \<Rightarrow> real"
  assumes dl: "\<And>s. (l has_real_derivative l' s) (at s)"
    and neg: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> l' s < 0"
    and cont0: "isCont l' 0" and cont1: "isCont l' 1"
  obtains g where "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> g (l s) = s"
    and "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> (g has_real_derivative inverse (l' s)) (at (l s))"
proof -
  have near: "\<exists>d>0. \<forall>s. \<bar>s - x\<bar> < d \<longrightarrow> l' s < 0" if c: "isCont l' x" and n: "l' x < 0" for x
  proof -
    from c have "l' \<midarrow>x\<rightarrow> l' x" by (simp add: isCont_def)
    moreover have "0 < - l' x" using n by simp
    ultimately obtain d where d: "0 < d"
      "\<And>s. s \<noteq> x \<Longrightarrow> \<bar>s - x\<bar> < d \<Longrightarrow> \<bar>l' s - l' x\<bar> < - l' x"
      using LIM_D[of l' "l' x" x "- l' x"] by (auto simp: real_norm_def)
    have "l' s < 0" if "\<bar>s - x\<bar> < d" for s
    proof (cases "s = x")
      case True then show ?thesis using n by simp
    next
      case False from d(2)[OF False that] show ?thesis by linarith
    qed
    with d(1) show ?thesis by blast
  qed
  from near[OF cont0] neg[of 0] obtain d0 where d0: "0 < d0" "\<And>s. \<bar>s - 0\<bar> < d0 \<Longrightarrow> l' s < 0"
    by auto
  from near[OF cont1] neg[of 1] obtain d1 where d1: "0 < d1" "\<And>s. \<bar>s - 1\<bar> < d1 \<Longrightarrow> l' s < 0"
    by auto
  define \<delta> where "\<delta> = min d0 d1 / 2"
  have \<delta>: "0 < \<delta>" "\<delta> < d0" "\<delta> < d1" using d0(1) d1(1) by (auto simp: \<delta>_def)
  define I where "I = {- \<delta> .. 1 + \<delta>}"
  have negI: "l' s < 0" if "s \<in> I" for s
  proof -
    consider "s < 0" | "0 \<le> s \<and> s \<le> 1" | "1 < s" by linarith
    then show ?thesis
    proof cases
      case 1 then show ?thesis using that \<delta> by (intro d0(2)) (auto simp: I_def)
    next
      case 2 then show ?thesis using neg by simp
    next
      case 3 then show ?thesis using that \<delta> by (intro d1(2)) (auto simp: I_def)
    qed
  qed
  have dec: "l y < l x" if "x \<in> I" "y \<in> I" "x < y" for x y
  proof (rule DERIV_neg_imp_decreasing[OF that(3)])
    fix r assume "x \<le> r" "r \<le> y"
    then have "r \<in> I" using that by (auto simp: I_def)
    with negI dl show "\<exists>z. (l has_real_derivative z) (at r) \<and> z < 0" by blast
  qed
  have inj: "inj_on l I"
  proof (rule inj_onI)
    fix x y assume xy: "x \<in> I" "y \<in> I" "l x = l y"
    show "x = y"
    proof (rule ccontr)
      assume "x \<noteq> y"
      then consider "x < y" | "y < x" by linarith
      then show False using dec[OF xy(1,2)] dec[OF xy(2,1)] xy(3) by cases auto
    qed
  qed
  define g where "g = the_inv_into I l"
  have gl: "g (l z) = z" if "z \<in> I" for z
    unfolding g_def by (rule the_inv_into_f_f[OF inj that])
  have lg: "l (g y) = y" if "l (1 + \<delta>) \<le> y" "y \<le> l (- \<delta>)" for y
  proof -
    have "\<exists>z. - \<delta> \<le> z \<and> z \<le> 1 + \<delta> \<and> l z = y"
    proof (rule IVT2[where f = l and a = "- \<delta>" and b = "1 + \<delta>" and y = y])
      show "l (1 + \<delta>) \<le> y" "y \<le> l (- \<delta>)" by fact+
      show "- \<delta> \<le> 1 + \<delta>" using \<delta> by simp
      show "\<forall>z. - \<delta> \<le> z \<and> z \<le> 1 + \<delta> \<longrightarrow> isCont l z"
        using DERIV_isCont[OF dl] by blast
    qed
    then obtain z where z: "z \<in> I" "l z = y" by (auto simp: I_def)
    then show ?thesis using gl[OF z(1)] by simp
  qed
  show ?thesis
  proof (rule that[of g])
    fix s :: real assume s: "0 \<le> s" "s \<le> 1"
    then have sI: "s \<in> I" using \<delta> by (simp add: I_def)
    show "g (l s) = s" by (rule gl[OF sI])
    show "(g has_real_derivative inverse (l' s)) (at (l s))"
    proof (rule DERIV_inverse_function[where f = l and a = "l (1 + \<delta>)" and b = "l (- \<delta>)"])
      show "(l has_real_derivative l' s) (at (g (l s)))" using dl[of s] gl[OF sI] by simp
      show "l' s \<noteq> 0" using neg[OF s] by simp
      show "l (1 + \<delta>) < l s" by (rule dec) (use s \<delta> in \<open>auto simp: I_def\<close>)
      show "l s < l (- \<delta>)" by (rule dec) (use s \<delta> in \<open>auto simp: I_def\<close>)
      show "l (g y) = y" if "l (1 + \<delta>) < y" "y < l (- \<delta>)" for y
        by (rule lg) (use that in auto)
      show "isCont g (l s)"
      proof (rule isCont_inverse_function[where f = l and d = \<delta>])
        show "0 < \<delta>" by fact
        show "g (l z) = z" if "\<bar>z - s\<bar> \<le> \<delta>" for z
          by (rule gl) (use that s in \<open>auto simp: I_def\<close>)
        show "isCont l z" if "\<bar>z - s\<bar> \<le> \<delta>" for z by (rule DERIV_isCont[OF dl])
      qed
    qed
  qed
qed

text \<open>
  The rate of the comparison function at a point of a wall. With
  $d = p' \cdot F > 0$ the wall's lateral coordinate has derivative $-x'/d$ in the
  level, and $F_x - (x'/d)\,|F|^2 = \mp F_y\,(p' \times F)/d$.
\<close>

lemma wall_rate_a:
  fixes fa fb u' v' :: real
  assumes d: "0 < u' * fa + v' * fb"
  shows "fa + u' * inverse (- (u' * fa + v' * fb)) * (fa\<^sup>2 + fb\<^sup>2)
    = - (fb * (u' * fb - v' * fa)) / (u' * fa + v' * fb)"
proof -
  have nz: "u' * fa + v' * fb \<noteq> 0" using d by simp
  have "fa + u' * inverse (- (u' * fa + v' * fb)) * (fa\<^sup>2 + fb\<^sup>2)
      = (fa * (u' * fa + v' * fb) - u' * (fa\<^sup>2 + fb\<^sup>2)) / (u' * fa + v' * fb)"
    using nz by (simp add: field_simps)
  also have "fa * (u' * fa + v' * fb) - u' * (fa\<^sup>2 + fb\<^sup>2) = - (fb * (u' * fb - v' * fa))"
    by (simp add: power2_eq_square algebra_simps)
  finally show ?thesis .
qed

lemma wall_rate_b:
  fixes fa fb u' v' :: real
  assumes d: "0 < u' * fa + v' * fb"
  shows "fb + v' * inverse (- (u' * fa + v' * fb)) * (fa\<^sup>2 + fb\<^sup>2)
    = fa * (u' * fb - v' * fa) / (u' * fa + v' * fb)"
proof -
  have nz: "u' * fa + v' * fb \<noteq> 0" using d by simp
  have "fb + v' * inverse (- (u' * fa + v' * fb)) * (fa\<^sup>2 + fb\<^sup>2)
      = (fb * (u' * fa + v' * fb) - v' * (fa\<^sup>2 + fb\<^sup>2)) / (u' * fa + v' * fb)"
    using nz by (simp add: field_simps)
  also have "fb * (u' * fa + v' * fb) - v' * (fa\<^sup>2 + fb\<^sup>2) = fa * (u' * fb - v' * fa)"
    by (simp add: power2_eq_square algebra_simps)
  finally show ?thesis .
qed

section \<open>The loss along a curve and across a box\<close>

lemma (in descent) L_along:
  assumes du: "(u has_real_derivative u') (at s)" and dv: "(v has_real_derivative v') (at s)"
  shows "((\<lambda>r. L (u r) (v r)) has_real_derivative
      - (u' * Fa (u s) (v s) + v' * Fb (u s) (v s))) (at s)"
proof -
  have dAv: "((\<lambda>r. A (v r)) has_real_derivative A' (v s) * v') (at s)"
    by (rule DERIV_chain2[OF dA dv])
  have dBv: "((\<lambda>r. B (v r)) has_real_derivative B' (v s) * v') (at s)"
    by (rule DERIV_chain2[OF dB dv])
  have d2u: "((\<lambda>r. 2 * u r) has_real_derivative 2 * u') (at s)"
    by (rule DERIV_cmult[OF du])
  have dsq: "((\<lambda>r. (u r)\<^sup>2) has_real_derivative 2 * u s * u') (at s)"
    using DERIV_power[OF du, of 2] by (simp add: mult_ac)
  have e1: "((\<lambda>r. 2 * u r * B (v r)) has_real_derivative
      2 * u' * B (v s) + B' (v s) * v' * (2 * u s)) (at s)"
    by (rule DERIV_mult[OF d2u dBv])
  have e2: "((\<lambda>r. (u r)\<^sup>2 * A (v r)) has_real_derivative
      2 * u s * u' * A (v s) + A' (v s) * v' * (u s)\<^sup>2) (at s)"
    by (rule DERIV_mult[OF dsq dAv])
  have "((\<lambda>r. C - 2 * u r * B (v r) + (u r)\<^sup>2 * A (v r)) has_real_derivative
      0 - (2 * u' * B (v s) + B' (v s) * v' * (2 * u s))
        + (2 * u s * u' * A (v s) + A' (v s) * v' * (u s)\<^sup>2)) (at s)"
    by (rule DERIV_add[OF DERIV_diff[OF DERIV_const e1] e2])
  moreover have "0 - (2 * u' * B (v s) + B' (v s) * v' * (2 * u s))
        + (2 * u s * u' * A (v s) + A' (v s) * v' * (u s)\<^sup>2)
      = - (u' * Fa (u s) (v s) + v' * Fb (u s) (v s))"
    by (simp add: Fa_def Fb_def power2_eq_square algebra_simps)
  ultimately show ?thesis by (simp add: L_def)
qed

lemma (in descent) L_dq: "((\<lambda>r. L p r) has_real_derivative - Fb p q) (at q)"
  using L_along[of "\<lambda>r. p" 0 q "\<lambda>r. r" 1] by simp

lemma (in descent) L_dp: "((\<lambda>r. L r q) has_real_derivative - Fa p q) (at p)"
  using L_along[of "\<lambda>r. r" 1 p "\<lambda>r. q" 0] by simp

text \<open>
  Where the travel component of the field keeps one sign on a box, the loss is
  strictly monotone along the travel coordinate: two points of the box with the
  same lateral coordinate and the same level are one point.
\<close>

lemma (in descent) level_inj:
  assumes sg: "sg = 1 \<or> sg = - 1"
    and travel: "\<And>p q. a_lo \<le> p \<Longrightarrow> p \<le> a_hi \<Longrightarrow> b_lo \<le> q \<Longrightarrow> q \<le> b_hi
        \<Longrightarrow> 0 < sg * Ftrv la p q"
    and b1: "a_lo \<le> p1" "p1 \<le> a_hi" "b_lo \<le> q1" "q1 \<le> b_hi"
    and b2: "a_lo \<le> p2" "p2 \<le> a_hi" "b_lo \<le> q2" "q2 \<le> b_hi"
    and same: "lat la p1 q1 = lat la p2 q2" "L p1 q1 = L p2 q2"
  shows "p1 = p2 \<and> q1 = q2"
proof (cases la)
  case True
  have key: "L p x \<noteq> L p y"
    if "a_lo \<le> p" "p \<le> a_hi" "b_lo \<le> x" "x < y" "y \<le> b_hi" for p x y
  proof -
    have sgn: "0 < sg * Fb p r" if "x \<le> r" "r \<le> y" for r
      using travel[of p r] True that \<open>a_lo \<le> p\<close> \<open>p \<le> a_hi\<close> \<open>b_lo \<le> x\<close> \<open>y \<le> b_hi\<close>
      by (simp add: Ftrv_def)
    from sg show ?thesis
    proof
      assume s1: "sg = 1"
      have "L p y < L p x"
      proof (rule DERIV_neg_imp_decreasing[OF \<open>x < y\<close>])
        fix r assume "x \<le> r" "r \<le> y"
        from sgn[OF this] s1 L_dq[of p r]
        show "\<exists>z. ((\<lambda>r. L p r) has_real_derivative z) (at r) \<and> z < 0" by auto
      qed
      then show ?thesis by simp
    next
      assume s1: "sg = - 1"
      have "L p x < L p y"
      proof (rule DERIV_pos_imp_increasing[OF \<open>x < y\<close>])
        fix r assume "x \<le> r" "r \<le> y"
        from sgn[OF this] s1 L_dq[of p r]
        show "\<exists>z. ((\<lambda>r. L p r) has_real_derivative z) (at r) \<and> 0 < z" by auto
      qed
      then show ?thesis by simp
    qed
  qed
  from same(1) True have p: "p1 = p2" by (simp add: lat_def)
  have "q1 = q2"
  proof (rule ccontr)
    assume "q1 \<noteq> q2"
    then consider "q1 < q2" | "q2 < q1" by linarith
    then show False
      using key[of p1 q1 q2] key[of p1 q2 q1] b1 b2 same(2) p by cases auto
  qed
  with p show ?thesis by simp
next
  case False
  have key: "L x q \<noteq> L y q"
    if "b_lo \<le> q" "q \<le> b_hi" "a_lo \<le> x" "x < y" "y \<le> a_hi" for q x y
  proof -
    have sgn: "0 < sg * Fa r q" if "x \<le> r" "r \<le> y" for r
      using travel[of r q] False that \<open>b_lo \<le> q\<close> \<open>q \<le> b_hi\<close> \<open>a_lo \<le> x\<close> \<open>y \<le> a_hi\<close>
      by (simp add: Ftrv_def)
    from sg show ?thesis
    proof
      assume s1: "sg = 1"
      have "L y q < L x q"
      proof (rule DERIV_neg_imp_decreasing[OF \<open>x < y\<close>])
        fix r assume "x \<le> r" "r \<le> y"
        from sgn[OF this] s1 L_dp[of q r]
        show "\<exists>z. ((\<lambda>r. L r q) has_real_derivative z) (at r) \<and> z < 0" by auto
      qed
      then show ?thesis by simp
    next
      assume s1: "sg = - 1"
      have "L x q < L y q"
      proof (rule DERIV_pos_imp_increasing[OF \<open>x < y\<close>])
        fix r assume "x \<le> r" "r \<le> y"
        from sgn[OF this] s1 L_dp[of q r]
        show "\<exists>z. ((\<lambda>r. L r q) has_real_derivative z) (at r) \<and> 0 < z" by auto
      qed
      then show ?thesis by simp
    qed
  qed
  from same(1) False have q: "q1 = q2" by (simp add: lat_def)
  have "p1 = p2"
  proof (rule ccontr)
    assume "p1 \<noteq> p2"
    then consider "p1 < p2" | "p2 < p1" by linarith
    then show False
      using key[of q1 p1 p2] key[of q1 p2 p1] b1 b2 same(2) q by cases auto
  qed
  with q show ?thesis by simp
qed

section \<open>One band of a fan cell\<close>

text \<open>
  An arc $(u, v)$ on $[0, 1]$ along which the loss strictly decreases
  ($p' \cdot F > 0$), from at least \<open>c0\<close> to at most \<open>c1\<close>, is a graph of the
  lateral coordinate over the levels of the band.
\<close>

lemma (in descent) wall_graph:
  fixes u v u' v' :: "real \<Rightarrow> real"
  assumes du: "\<And>s. (u has_real_derivative u' s) (at s)"
    and dv: "\<And>s. (v has_real_derivative v' s) (at s)"
    and dot: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> 0 < u' s * Fa (u s) (v s) + v' s * Fb (u s) (v s)"
    and cont: "isCont (\<lambda>s. u' s * Fa (u s) (v s) + v' s * Fb (u s) (v s)) 0"
      "isCont (\<lambda>s. u' s * Fa (u s) (v s) + v' s * Fb (u s) (v s)) 1"
    and cover: "c0 \<le> L (u 0) (v 0)" "L (u 1) (v 1) \<le> c1"
  obtains xi d where
    "\<And>c. c1 \<le> c \<Longrightarrow> c \<le> c0 \<Longrightarrow> (xi has_real_derivative d c) (at c)"
    "\<And>c. c1 \<le> c \<Longrightarrow> c \<le> c0 \<Longrightarrow> \<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> L (u s) (v s) = c
        \<and> xi c = lat la (u s) (v s)
        \<and> d c = (if la then u' s else v' s)
            * inverse (- (u' s * Fa (u s) (v s) + v' s * Fb (u s) (v s)))"
    "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> xi (L (u s) (v s)) = lat la (u s) (v s)"
proof -
  define l where "l s = L (u s) (v s)" for s
  define l' where "l' s = - (u' s * Fa (u s) (v s) + v' s * Fb (u s) (v s))" for s
  define w where "w s = lat la (u s) (v s)" for s
  define w' where "w' s = (if la then u' s else v' s)" for s
  have l_fun: "l = (\<lambda>s. L (u s) (v s))" by (simp add: l_def fun_eq_iff)
  have l'_fun: "l' = (\<lambda>s. - (u' s * Fa (u s) (v s) + v' s * Fb (u s) (v s)))"
    by (simp add: l'_def fun_eq_iff)
  have dl: "(l has_real_derivative l' s) (at s)" for s
    unfolding l_fun l'_def by (rule L_along[OF du dv])
  have dw: "(w has_real_derivative w' s) (at s)" for s
  proof (cases la)
    case True
    then have "w = u" by (simp add: w_def lat_def fun_eq_iff)
    then show ?thesis using du[of s] True by (simp add: w'_def)
  next
    case False
    then have "w = v" by (simp add: w_def lat_def fun_eq_iff)
    then show ?thesis using dv[of s] False by (simp add: w'_def)
  qed
  have neg: "l' s < 0" if "0 \<le> s" "s \<le> 1" for s using dot[OF that] by (simp add: l'_def)
  have c0': "isCont l' 0" unfolding l'_fun by (rule isCont_minus[OF cont(1)])
  have c1': "isCont l' 1" unfolding l'_fun by (rule isCont_minus[OF cont(2)])
  obtain g where g: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> g (l s) = s"
    and dg: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> (g has_real_derivative inverse (l' s)) (at (l s))"
    using level_graph[of l l', OF dl neg c0' c1'] by blast
  have par: "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> l s = c" if "c1 \<le> c" "c \<le> c0" for c
  proof (rule IVT2[where f = l and a = 0 and b = 1 and y = c])
    show "l 1 \<le> c" using cover(2) that by (simp add: l_def)
    show "c \<le> l 0" using cover(1) that by (simp add: l_def)
    show "(0::real) \<le> 1" by simp
    show "\<forall>z. 0 \<le> z \<and> z \<le> 1 \<longrightarrow> isCont l z" using DERIV_isCont[OF dl] by blast
  qed
  define xi where "xi c = w (g c)" for c
  define d where "d c = w' (g c) * inverse (l' (g c))" for c
  have xi_fun: "xi = (\<lambda>c. w (g c))" by (simp add: xi_def fun_eq_iff)
  show ?thesis
  proof (rule that[of xi d])
    fix c assume c: "c1 \<le> c" "c \<le> c0"
    from par[OF c] obtain s where s: "0 \<le> s" "s \<le> 1" "l s = c" by blast
    have gs: "g c = s" using g[OF s(1,2)] s(3) by simp
    have "(g has_real_derivative inverse (l' s)) (at c)" using dg[OF s(1,2)] s(3) by simp
    from DERIV_chain2[OF dw[of "g c"] this]
    show "(xi has_real_derivative d c) (at c)" by (simp add: xi_fun d_def gs)
    have "L (u s) (v s) = c" using s(3) by (simp add: l_def)
    moreover have "xi c = lat la (u s) (v s)" by (simp add: xi_def gs w_def)
    moreover have "d c = (if la then u' s else v' s)
        * inverse (- (u' s * Fa (u s) (v s) + v' s * Fb (u s) (v s)))"
      by (simp add: d_def gs w'_def l'_def)
    ultimately show "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> L (u s) (v s) = c \<and> xi c = lat la (u s) (v s)
        \<and> d c = (if la then u' s else v' s)
            * inverse (- (u' s * Fa (u s) (v s) + v' s * Fb (u s) (v s)))"
      using s(1,2) by blast
  next
    fix s :: real assume s: "0 \<le> s" "s \<le> 1"
    show "xi (L (u s) (v s)) = lat la (u s) (v s)"
      using g[OF s] by (simp add: xi_def w_def l_def)
  qed
qed

text \<open>
  The band. The box carries one sign of the travel component of the field and
  has the band's levels nowhere on its two travel edges. The two walls are
  arcs inside the box, strictly inside laterally, along which the loss
  decreases through the whole band and $p' \times F$ has the sign that turns
  the flow inward. An orbit that is between the walls at a level of the band
  stays between them, at equal level, for as long as it is in the band.
\<close>

theorem (in descent) fan_band:
  fixes uh vh uh' vh' ul vl ul' vl' :: "real \<Rightarrow> real"
  assumes orb: "orbit_on {t0..T} a b"
    and sg: "sg = 1 \<or> sg = - 1"
    and travel: "\<And>p q. a_lo \<le> p \<Longrightarrow> p \<le> a_hi \<Longrightarrow> b_lo \<le> q \<Longrightarrow> q \<le> b_hi
        \<Longrightarrow> 0 < sg * Ftrv la p q"
    and edges: "\<And>p q. a_lo \<le> p \<Longrightarrow> p \<le> a_hi \<Longrightarrow> b_lo \<le> q \<Longrightarrow> q \<le> b_hi
        \<Longrightarrow> (if la then q = b_lo \<or> q = b_hi else p = a_lo \<or> p = a_hi)
        \<Longrightarrow> L p q < c1 \<or> c0 < L p q"
    and duh: "\<And>s. (uh has_real_derivative uh' s) (at s)"
    and dvh: "\<And>s. (vh has_real_derivative vh' s) (at s)"
    and dul: "\<And>s. (ul has_real_derivative ul' s) (at s)"
    and dvl: "\<And>s. (vl has_real_derivative vl' s) (at s)"
    and boxh: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1
        \<Longrightarrow> a_lo \<le> uh s \<and> uh s \<le> a_hi \<and> b_lo \<le> vh s \<and> vh s \<le> b_hi"
    and boxl: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1
        \<Longrightarrow> a_lo \<le> ul s \<and> ul s \<le> a_hi \<and> b_lo \<le> vl s \<and> vl s \<le> b_hi"
    and strict_h: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> lat la (uh s) (vh s) < lat la a_hi b_hi"
    and strict_l: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> lat la a_lo b_lo < lat la (ul s) (vl s)"
    and doth: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1
        \<Longrightarrow> 0 < uh' s * Fa (uh s) (vh s) + vh' s * Fb (uh s) (vh s)"
    and dotl: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1
        \<Longrightarrow> 0 < ul' s * Fa (ul s) (vl s) + vl' s * Fb (ul s) (vl s)"
    and conth: "isCont (\<lambda>s. uh' s * Fa (uh s) (vh s) + vh' s * Fb (uh s) (vh s)) 0"
      "isCont (\<lambda>s. uh' s * Fa (uh s) (vh s) + vh' s * Fb (uh s) (vh s)) 1"
    and contl: "isCont (\<lambda>s. ul' s * Fa (ul s) (vl s) + vl' s * Fb (ul s) (vl s)) 0"
      "isCont (\<lambda>s. ul' s * Fa (ul s) (vl s) + vl' s * Fb (ul s) (vl s)) 1"
    and crh: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> 0 < sg * (if la then 1 else - 1)
        * (uh' s * Fb (uh s) (vh s) - vh' s * Fa (uh s) (vh s))"
    and crl: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> sg * (if la then 1 else - 1)
        * (ul' s * Fb (ul s) (vl s) - vl' s * Fa (ul s) (vl s)) < 0"
    and coverh: "c0 \<le> L (uh 0) (vh 0)" "L (uh 1) (vh 1) \<le> c1"
    and coverl: "c0 \<le> L (ul 0) (vl 0)" "L (ul 1) (vl 1) \<le> c1"
    and top: "L (a t0) (b t0) \<le> c0" and bottom: "c1 \<le> L (a T) (b T)"
    and start_box: "a_lo \<le> a t0" "a t0 \<le> a_hi" "b_lo \<le> b t0" "b t0 \<le> b_hi"
    and start_h: "0 \<le> sh0" "sh0 \<le> 1" "L (uh sh0) (vh sh0) = L (a t0) (b t0)"
      "lat la (a t0) (b t0) \<le> lat la (uh sh0) (vh sh0)"
    and start_l: "0 \<le> sl0" "sl0 \<le> 1" "L (ul sl0) (vl sl0) = L (a t0) (b t0)"
      "lat la (ul sl0) (vl sl0) \<le> lat la (a t0) (b t0)"
    and t: "t0 \<le> t" "t \<le> T"
  shows "\<exists>sh sl. 0 \<le> sh \<and> sh \<le> 1 \<and> 0 \<le> sl \<and> sl \<le> 1
      \<and> L (uh sh) (vh sh) = L (a t) (b t) \<and> L (ul sl) (vl sl) = L (a t) (b t)
      \<and> lat la (ul sl) (vl sl) \<le> lat la (a t) (b t)
      \<and> lat la (a t) (b t) \<le> lat la (uh sh) (vh sh)
      \<and> a_lo < a t \<and> a t < a_hi \<and> b_lo < b t \<and> b t < b_hi"
proof -
  obtain xih dh where
    dxih: "\<And>c. c1 \<le> c \<Longrightarrow> c \<le> c0 \<Longrightarrow> (xih has_real_derivative dh c) (at c)"
    and ph: "\<And>c. c1 \<le> c \<Longrightarrow> c \<le> c0 \<Longrightarrow> \<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> L (uh s) (vh s) = c
        \<and> xih c = lat la (uh s) (vh s)
        \<and> dh c = (if la then uh' s else vh' s)
            * inverse (- (uh' s * Fa (uh s) (vh s) + vh' s * Fb (uh s) (vh s)))"
    and xh: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> xih (L (uh s) (vh s)) = lat la (uh s) (vh s)"
    using wall_graph[of uh uh' vh vh' c0 c1 la, OF duh dvh doth conth coverh] by blast
  obtain xil dl where
    dxil: "\<And>c. c1 \<le> c \<Longrightarrow> c \<le> c0 \<Longrightarrow> (xil has_real_derivative dl c) (at c)"
    and pl: "\<And>c. c1 \<le> c \<Longrightarrow> c \<le> c0 \<Longrightarrow> \<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> L (ul s) (vl s) = c
        \<and> xil c = lat la (ul s) (vl s)
        \<and> dl c = (if la then ul' s else vl' s)
            * inverse (- (ul' s * Fa (ul s) (vl s) + vl' s * Fb (ul s) (vl s)))"
    and xl: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> xil (L (ul s) (vl s)) = lat la (ul s) (vl s)"
    using wall_graph[of ul ul' vl vl' c0 c1 la, OF dul dvl dotl contl coverl] by blast
  have sgn_pos: "0 < x * y" if "0 < sg * x" "0 < sg * y" for x y :: real
    using sg that by (auto simp: zero_less_mult_iff)
  have sgn_neg: "x * y < 0" if "0 < sg * x" "sg * y < 0" for x y :: real
    using sg that by (auto simp: mult_less_0_iff)
  have band: "c1 \<le> L (a s) (b s) \<and> L (a s) (b s) \<le> c0" if "t0 \<le> s" "s \<le> T" for s
  proof -
    have "L (a s) (b s) \<le> L (a t0) (b t0)" by (rule loss_antimono[OF orb]) (use that in auto)
    moreover have "L (a T) (b T) \<le> L (a s) (b s)" by (rule loss_antimono[OF orb]) (use that in auto)
    ultimately show ?thesis using top bottom by simp
  qed
  have cell: "xil (L (a t) (b t)) \<le> lat la (a t) (b t) \<and> lat la (a t) (b t) \<le> xih (L (a t) (b t))
      \<and> a_lo < a t \<and> a t < a_hi \<and> b_lo < b t \<and> b t < b_hi"
  proof (rule level_cell[where xi_hi = xih and xi_lo = xil and d_hi = dh and d_lo = dl
        and ?c0.0 = c0 and ?c1.0 = c1 and la = la, OF orb dxih dxil top bottom _ _ start_box _ _ _ t])
    show "xil (L (a t0) (b t0)) \<le> lat la (a t0) (b t0)"
      using xl[OF start_l(1,2)] start_l(3,4) by simp
    show "lat la (a t0) (b t0) \<le> xih (L (a t0) (b t0))"
      using xh[OF start_h(1,2)] start_h(3,4) by simp
  next
    fix p q assume bx: "a_lo \<le> p" "p \<le> a_hi" "b_lo \<le> q" "q \<le> b_hi"
      and bd: "c1 \<le> L p q" "L p q \<le> c0"
      and lo: "xil (L p q) \<le> lat la p q" and hi: "lat la p q \<le> xih (L p q)"
    from ph[OF bd] obtain s where s: "0 \<le> s" "s \<le> 1" "xih (L p q) = lat la (uh s) (vh s)" by blast
    from pl[OF bd] obtain r where r: "0 \<le> r" "r \<le> 1" "xil (L p q) = lat la (ul r) (vl r)" by blast
    have up: "lat la p q < lat la a_hi b_hi" using strict_h[OF s(1,2)] hi s(3) by simp
    have dn: "lat la a_lo b_lo < lat la p q" using strict_l[OF r(1,2)] lo r(3) by simp
    show "a_lo < p \<and> p < a_hi \<and> b_lo < q \<and> q < b_hi"
    proof (cases la)
      case True
      have "q \<noteq> b_lo" "q \<noteq> b_hi" using edges[OF bx] True bd by auto
      then show ?thesis using up dn True bx by (simp add: lat_def)
    next
      case False
      have "p \<noteq> a_lo" "p \<noteq> a_hi" using edges[OF bx] False bd by auto
      then show ?thesis using up dn False bx by (simp add: lat_def)
    qed
  next
    fix p q assume bx: "a_lo \<le> p" "p \<le> a_hi" "b_lo \<le> q" "q \<le> b_hi"
      and bd: "c1 \<le> L p q" "L p q \<le> c0" and on: "lat la p q = xih (L p q)"
    from ph[OF bd] obtain s where s: "0 \<le> s" "s \<le> 1" "L (uh s) (vh s) = L p q"
      "xih (L p q) = lat la (uh s) (vh s)"
      "dh (L p q) = (if la then uh' s else vh' s)
          * inverse (- (uh' s * Fa (uh s) (vh s) + vh' s * Fb (uh s) (vh s)))" by blast
    from boxh[OF s(1,2)] have bw: "a_lo \<le> uh s" "uh s \<le> a_hi" "b_lo \<le> vh s" "vh s \<le> b_hi"
      by simp_all
    have "uh s = p \<and> vh s = q"
      by (rule level_inj[OF sg travel bw bx]) (use on s(3,4) in simp_all)
    then have pq: "uh s = p" "vh s = q" by simp_all
    have dt: "0 < uh' s * Fa p q + vh' s * Fb p q" using doth[OF s(1,2)] pq by simp
    have tr: "0 < sg * Ftrv la p q" by (rule travel[OF bx])
    have cr: "0 < sg * (if la then 1 else - 1) * (uh' s * Fb p q - vh' s * Fa p q)"
      using crh[OF s(1,2)] pq by simp
    show "Flat la p q + dh (L p q) * ((Fa p q)\<^sup>2 + (Fb p q)\<^sup>2) < 0"
    proof (cases la)
      case True
      have "0 < Fb p q * (uh' s * Fb p q - vh' s * Fa p q)"
        by (rule sgn_pos) (use tr cr True in \<open>simp_all add: Ftrv_def\<close>)
      then have "- (Fb p q * (uh' s * Fb p q - vh' s * Fa p q)) / (uh' s * Fa p q + vh' s * Fb p q) < 0"
        using dt by (simp add: divide_neg_pos)
      then show ?thesis using wall_rate_a[OF dt] True s(5) pq by (simp add: Flat_def)
    next
      case False
      have "Fa p q * (uh' s * Fb p q - vh' s * Fa p q) < 0"
        by (rule sgn_neg) (use tr cr False in \<open>simp_all add: Ftrv_def\<close>)
      then have "Fa p q * (uh' s * Fb p q - vh' s * Fa p q) / (uh' s * Fa p q + vh' s * Fb p q) < 0"
        using dt by (simp add: divide_neg_pos)
      then show ?thesis using wall_rate_b[OF dt] False s(5) pq by (simp add: Flat_def)
    qed
  next
    fix p q assume bx: "a_lo \<le> p" "p \<le> a_hi" "b_lo \<le> q" "q \<le> b_hi"
      and bd: "c1 \<le> L p q" "L p q \<le> c0" and on: "lat la p q = xil (L p q)"
    from pl[OF bd] obtain s where s: "0 \<le> s" "s \<le> 1" "L (ul s) (vl s) = L p q"
      "xil (L p q) = lat la (ul s) (vl s)"
      "dl (L p q) = (if la then ul' s else vl' s)
          * inverse (- (ul' s * Fa (ul s) (vl s) + vl' s * Fb (ul s) (vl s)))" by blast
    from boxl[OF s(1,2)] have bw: "a_lo \<le> ul s" "ul s \<le> a_hi" "b_lo \<le> vl s" "vl s \<le> b_hi"
      by simp_all
    have "ul s = p \<and> vl s = q"
      by (rule level_inj[OF sg travel bw bx]) (use on s(3,4) in simp_all)
    then have pq: "ul s = p" "vl s = q" by simp_all
    have dt: "0 < ul' s * Fa p q + vl' s * Fb p q" using dotl[OF s(1,2)] pq by simp
    have tr: "0 < sg * Ftrv la p q" by (rule travel[OF bx])
    have cr: "sg * (if la then 1 else - 1) * (ul' s * Fb p q - vl' s * Fa p q) < 0"
      using crl[OF s(1,2)] pq by simp
    show "0 < Flat la p q + dl (L p q) * ((Fa p q)\<^sup>2 + (Fb p q)\<^sup>2)"
    proof (cases la)
      case True
      have "Fb p q * (ul' s * Fb p q - vl' s * Fa p q) < 0"
        by (rule sgn_neg) (use tr cr True in \<open>simp_all add: Ftrv_def\<close>)
      then have "0 < - (Fb p q * (ul' s * Fb p q - vl' s * Fa p q)) / (ul' s * Fa p q + vl' s * Fb p q)"
        using dt by (simp add: divide_neg_pos)
      then show ?thesis using wall_rate_a[OF dt] True s(5) pq by (simp add: Flat_def)
    next
      case False
      have "0 < Fa p q * (ul' s * Fb p q - vl' s * Fa p q)"
        by (rule sgn_pos) (use tr cr False in \<open>simp_all add: Ftrv_def\<close>)
      then have "0 < Fa p q * (ul' s * Fb p q - vl' s * Fa p q) / (ul' s * Fa p q + vl' s * Fb p q)"
        using dt by (simp add: zero_less_divide_iff)
      then show ?thesis using wall_rate_b[OF dt] False s(5) pq by (simp add: Flat_def)
    qed
  qed
  from band[OF t] have bd: "c1 \<le> L (a t) (b t)" "L (a t) (b t) \<le> c0" by simp_all
  from ph[OF bd] obtain sh where sh: "0 \<le> sh" "sh \<le> 1" "L (uh sh) (vh sh) = L (a t) (b t)"
    "xih (L (a t) (b t)) = lat la (uh sh) (vh sh)" by blast
  from pl[OF bd] obtain sl where sl: "0 \<le> sl" "sl \<le> 1" "L (ul sl) (vl sl) = L (a t) (b t)"
    "xil (L (a t) (b t)) = lat la (ul sl) (vl sl)" by blast
  from cell sh sl show ?thesis by auto
qed

end
