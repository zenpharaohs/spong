(*  spong: fan pieces read with straight rungs.
    In a box where the travel component of the field has one sign, a wall arc
    along which the travel coordinate is strictly monotone is a graph of the
    lateral coordinate over it.  A band is the set between two such arcs over a
    stretch of the travel coordinate; its rungs are straight segments.
*)

theory Straight
  imports Graph_Cell
begin

section \<open>Barriers that need a derivative only where the past is good\<close>

text \<open>
  The same as \<open>barriers\<close>, but a function needs its derivative at a time only if
  all the functions were non-positive up to that time. A fence that is a graph
  over a stretch has no derivative beyond the stretch, and an orbit is over the
  stretch as long as the barrier of the entry rung holds.
\<close>

lemma barriers_weak:
  fixes \<phi> \<phi>' :: "'i \<Rightarrow> real \<Rightarrow> real"
  assumes fin: "finite J"
    and d: "\<And>j t. j \<in> J \<Longrightarrow> t0 \<le> t \<Longrightarrow> t \<le> T
        \<Longrightarrow> (\<And>k s. k \<in> J \<Longrightarrow> t0 \<le> s \<Longrightarrow> s < t \<Longrightarrow> \<phi> k s \<le> 0)
        \<Longrightarrow> (\<phi> j has_real_derivative \<phi>' j t) (at t)"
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
  text \<open>the supremum is attained\<close>
  have before: "\<phi> k s \<le> 0" if "k \<in> J" "t0 \<le> s" "s < \<tau>" for k s
  proof -
    from that(3) obtain u where "u \<in> S" "s < u"
      unfolding \<tau>_def using less_cSup_iff[OF _ bdd, of s] t0S by blast
    then show ?thesis using that(1,2) by (auto simp: S_def good_def)
  qed
  text \<open>positivity and negativity persist nearby\<close>
  have near_pos: "\<exists>e>0. \<forall>s. \<bar>s - u\<bar> < e \<longrightarrow> 0 < \<phi> k s"
    if "k \<in> J" "t0 \<le> u" "u \<le> T" "0 < \<phi> k u"
      and bf: "\<And>i s. i \<in> J \<Longrightarrow> t0 \<le> s \<Longrightarrow> s < u \<Longrightarrow> \<phi> i s \<le> 0" for k u
  proof -
    have "isCont (\<phi> k) u" by (rule DERIV_isCont[OF d[OF that(1,2,3) bf]])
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
    if "k \<in> J" "t0 \<le> u" "u \<le> T" "\<phi> k u < 0"
      and bf: "\<And>i s. i \<in> J \<Longrightarrow> t0 \<le> s \<Longrightarrow> s < u \<Longrightarrow> \<phi> i s \<le> 0" for k u
  proof -
    have "isCont (\<phi> k) u" by (rule DERIV_isCont[OF d[OF that(1,2,3) bf]])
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
      from near_pos[OF k \<tau>_ge \<tau>_le this before]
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
      from DERIV_neg_dec_right[OF d[OF k \<tau>_ge \<tau>_le before] this]
      obtain e where "0 < e" "\<And>h. 0 < h \<Longrightarrow> h < e \<Longrightarrow> \<phi> k (\<tau> + h) < \<phi> k \<tau>" by blast
      then show ?thesis using True by (intro exI[of _ e]) (auto simp: less_imp_le)
    next
      case False
      then have "\<phi> k \<tau> < 0" using at_\<tau>[OF k] by simp
      from near_neg[OF k \<tau>_ge \<tau>_le this before]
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

lemma left_closed:
  fixes h :: "real \<Rightarrow> real"
  assumes c: "isCont h t" and lt: "t0 < t" and le: "\<And>s. t0 \<le> s \<Longrightarrow> s < t \<Longrightarrow> h s \<le> 0"
  shows "h t \<le> 0"
proof (rule ccontr)
  assume "\<not> h t \<le> 0"
  then have p: "0 < h t" by simp
  from c have "h \<midarrow>t\<rightarrow> h t" by (simp add: isCont_def)
  from LIM_D[OF this p] obtain e where e: "0 < e"
    "\<And>s. s \<noteq> t \<Longrightarrow> \<bar>s - t\<bar> < e \<Longrightarrow> \<bar>h s - h t\<bar> < h t"
    by (auto simp: real_norm_def)
  define s where "s = max t0 (t - e / 2)"
  have s: "t0 \<le> s" "s < t" and ne: "s \<noteq> t" and cl: "\<bar>s - t\<bar> < e" using lt e(1) by (auto simp: s_def)
  from e(2)[OF ne cl] le[OF s] show False by linarith
qed


section \<open>A funnel between two graphs\<close>

text \<open>
  Coordinates \<open>cx\<close>, \<open>cy\<close> along a motion, with rates \<open>fx\<close>, \<open>fy\<close>. The fences are
  graphs $y = up(x)$, $y = lo(x)$ over the stretch from \<open>x0\<close> to \<open>x1\<close>, in the
  direction \<open>sg\<close>. On the upper fence $f_y - up'\,f_x < 0$, on the lower
  $f_y - lo'\,f_x > 0$, and on the entry rung $sg\,f_x > 0$. Then a point that
  starts between the fences stays between them, past the entry rung, for as
  long as it has not passed the exit rung.
\<close>

lemma sfunnel:
  fixes cx cy fx fy up lo up' lo' :: "real \<Rightarrow> real"
  assumes dx: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> (cx has_real_derivative fx \<tau>) (at \<tau>)"
    and dy: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> (cy has_real_derivative fy \<tau>) (at \<tau>)"
    and sg: "sg = 1 \<or> sg = - 1"
    and dup: "\<And>x. sg * x0 \<le> sg * x \<Longrightarrow> sg * x \<le> sg * x1 \<Longrightarrow> (up has_real_derivative up' x) (at x)"
    and dlo: "\<And>x. sg * x0 \<le> sg * x \<Longrightarrow> sg * x \<le> sg * x1 \<Longrightarrow> (lo has_real_derivative lo' x) (at x)"
    and st: "sg * x0 \<le> sg * cx t0" "lo (cx t0) \<le> cy t0" "cy t0 \<le> up (cx t0)"
    and ex: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> sg * cx \<tau> \<le> sg * x1"
    and U: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> < T \<Longrightarrow> sg * x0 \<le> sg * cx \<tau> \<Longrightarrow> cy \<tau> = up (cx \<tau>)
      \<Longrightarrow> fy \<tau> - up' (cx \<tau>) * fx \<tau> < 0"
    and Lw: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> < T \<Longrightarrow> sg * x0 \<le> sg * cx \<tau> \<Longrightarrow> cy \<tau> = lo (cx \<tau>)
      \<Longrightarrow> 0 < fy \<tau> - lo' (cx \<tau>) * fx \<tau>"
    and R: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> < T \<Longrightarrow> cx \<tau> = x0 \<Longrightarrow> lo x0 \<le> cy \<tau> \<Longrightarrow> cy \<tau> \<le> up x0
      \<Longrightarrow> 0 < sg * fx \<tau>"
    and t: "t0 \<le> t" "t \<le> T"
  shows "sg * x0 \<le> sg * cx t \<and> lo (cx t) \<le> cy t \<and> cy t \<le> up (cx t)"
proof -
  define \<phi> where "\<phi> = (\<lambda>j::nat. if j = 0 then (\<lambda>\<tau>. cy \<tau> - up (cx \<tau>))
    else if j = 1 then (\<lambda>\<tau>. lo (cx \<tau>) - cy \<tau>) else (\<lambda>\<tau>. sg * (x0 - cx \<tau>)))"
  define \<phi>' where "\<phi>' = (\<lambda>(j::nat) \<tau>. if j = 0 then fy \<tau> - up' (cx \<tau>) * fx \<tau>
    else if j = 1 then lo' (cx \<tau>) * fx \<tau> - fy \<tau> else sg * (0 - fx \<tau>))"
  have J: "j = 0 \<or> j = 1 \<or> j = 2" if "j \<in> {0, 1, 2::nat}" for j using that by auto
  have \<phi>0: "\<phi> 0 \<tau> = cy \<tau> - up (cx \<tau>)" and \<phi>1: "\<phi> 1 \<tau> = lo (cx \<tau>) - cy \<tau>"
    "\<phi> (Suc 0) \<tau> = lo (cx \<tau>) - cy \<tau>" and \<phi>2: "\<phi> 2 \<tau> = sg * (x0 - cx \<tau>)" for \<tau>
    by (simp_all add: \<phi>_def)
  have all: "\<phi> j t \<le> 0" if "j \<in> {0, 1, 2::nat}" for j
  proof (rule barriers_weak[where \<phi> = \<phi> and \<phi>' = \<phi>' and J = "{0, 1, 2::nat}" and ?t0.0 = t0 and T = T,
        OF _ _ _ _ that t])
    show "finite {0, 1, 2::nat}" by simp
  next
    fix j \<tau> assume j: "j \<in> {0, 1, 2::nat}" and \<tau>: "t0 \<le> \<tau>" "\<tau> \<le> T"
      and bf: "\<And>k s. k \<in> {0, 1, 2::nat} \<Longrightarrow> t0 \<le> s \<Longrightarrow> s < \<tau> \<Longrightarrow> \<phi> k s \<le> 0"
    have de: "((\<lambda>s. sg * (x0 - cx s)) has_real_derivative sg * (0 - fx \<tau>)) (at \<tau>)"
      by (rule DERIV_cmult[OF DERIV_diff[OF DERIV_const dx[OF \<tau>]]])
    have lo0: "sg * x0 \<le> sg * cx \<tau>"
    proof (cases "\<tau> = t0")
      case True
      then show ?thesis using st(1) by simp
    next
      case False
      then have lt: "t0 < \<tau>" using \<tau> by simp
      have "sg * (x0 - cx \<tau>) \<le> 0"
      proof (rule left_closed[OF DERIV_isCont[OF de] lt])
        fix s assume s: "t0 \<le> s" "s < \<tau>"
        have "\<phi> 2 s \<le> 0" by (rule bf[OF _ s]) simp
        then show "sg * (x0 - cx s) \<le> 0" by (simp add: \<phi>2)
      qed
      then show ?thesis by (simp add: algebra_simps)
    qed
    have hi1: "sg * cx \<tau> \<le> sg * x1" by (rule ex[OF \<tau>])
    from J[OF j] show "(\<phi> j has_real_derivative \<phi>' j \<tau>) (at \<tau>)"
    proof (elim disjE)
      assume "j = 0"
      then show ?thesis unfolding \<phi>_def \<phi>'_def
        using DERIV_diff[OF dy[OF \<tau>] DERIV_chain2[OF dup[OF lo0 hi1] dx[OF \<tau>]]] by simp
    next
      assume "j = 1"
      then show ?thesis unfolding \<phi>_def \<phi>'_def
        using DERIV_diff[OF DERIV_chain2[OF dlo[OF lo0 hi1] dx[OF \<tau>]] dy[OF \<tau>]] by simp
    next
      assume "j = 2"
      then show ?thesis unfolding \<phi>_def \<phi>'_def using de by simp
    qed
  next
    fix j assume j: "j \<in> {0, 1, 2::nat}"
    from J[OF j] st show "\<phi> j t0 \<le> 0" by (auto simp: \<phi>_def algebra_simps)
  next
    fix j \<tau> assume j: "j \<in> {0, 1, 2::nat}" and \<tau>: "t0 \<le> \<tau>" "\<tau> < T" and z: "\<phi> j \<tau> = 0"
      and le: "\<And>k. k \<in> {0, 1, 2::nat} \<Longrightarrow> \<phi> k \<tau> \<le> 0"
    from le[of 0] le[of 1] le[of 2]
    have b: "cy \<tau> \<le> up (cx \<tau>)" "lo (cx \<tau>) \<le> cy \<tau>" "sg * x0 \<le> sg * cx \<tau>"
      by (simp_all add: \<phi>0 \<phi>1 \<phi>2 algebra_simps)
    from J[OF j] show "\<phi>' j \<tau> < 0"
    proof (elim disjE)
      assume j0: "j = 0"
      with z have "cy \<tau> = up (cx \<tau>)" by (simp add: \<phi>0)
      from U[OF \<tau> b(3) this] show ?thesis using j0 by (simp add: \<phi>'_def)
    next
      assume j1: "j = 1"
      with z have "cy \<tau> = lo (cx \<tau>)" by (simp add: \<phi>1)
      from Lw[OF \<tau> b(3) this] show ?thesis using j1 by (simp add: \<phi>'_def)
    next
      assume j2: "j = 2"
      with z have "sg * (x0 - cx \<tau>) = 0" by (simp add: \<phi>2)
      then have e: "cx \<tau> = x0" using sg by auto
      from R[OF \<tau> e] b e have "0 < sg * fx \<tau>" by simp
      then show ?thesis using j2 by (simp add: \<phi>'_def)
    qed
  qed
  from all[of 0] all[of 1] all[of 2] show ?thesis by (simp add: \<phi>0 \<phi>1 \<phi>2 algebra_simps)
qed


section \<open>An arc as a graph over a coordinate that is monotone along it\<close>

lemma arc_graph:
  fixes x y x' y' :: "real \<Rightarrow> real"
  assumes dxa: "\<And>s. (x has_real_derivative x' s) (at s)"
    and dya: "\<And>s. (y has_real_derivative y' s) (at s)"
    and sg: "sg = 1 \<or> sg = - 1"
    and mono: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> 0 < sg * x' s"
    and cont: "isCont x' 0" "isCont x' 1"
  obtains xi xi' where
    "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> xi (x s) = y s"
    "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> (xi has_real_derivative xi' (x s)) (at (x s))"
    "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> xi' (x s) = y' s / x' s"
    "\<And>c. sg * x 0 \<le> sg * c \<Longrightarrow> sg * c \<le> sg * x 1 \<Longrightarrow> \<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> x s = c"
proof -
  define l where "l = (\<lambda>s. - (sg * x s))"
  define l' where "l' = (\<lambda>s. - (sg * x' s))"
  have dl: "(l has_real_derivative l' s) (at s)" for s
    unfolding l_def l'_def by (rule DERIV_minus[OF DERIV_cmult[OF dxa]])
  have neg: "l' s < 0" if "0 \<le> s" "s \<le> 1" for s using mono[OF that] by (simp add: l'_def)
  have c0: "isCont l' 0" and c1: "isCont l' 1"
    unfolding l'_def using cont by (auto intro!: continuous_intros)
  obtain g where g: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> g (l s) = s"
    and dg: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> (g has_real_derivative inverse (l' s)) (at (l s))"
    using level_graph[of l l', OF dl neg c0 c1] by blast
  define xi where "xi = (\<lambda>c. y (g (- (sg * c))))"
  define xi' where "xi' = (\<lambda>c. y' (g (- (sg * c))) / x' (g (- (sg * c))))"
  have gs: "g (- (sg * x s)) = s" if "0 \<le> s" "s \<le> 1" for s using g[OF that] by (simp add: l_def)
  have p1: "xi (x s) = y s" if "0 \<le> s" "s \<le> 1" for s by (simp add: xi_def gs[OF that])
  have p3: "xi' (x s) = y' s / x' s" if "0 \<le> s" "s \<le> 1" for s by (simp add: xi'_def gs[OF that])
  have p2: "(xi has_real_derivative xi' (x s)) (at (x s))" if s: "0 \<le> s" "s \<le> 1" for s
  proof -
    have nz: "x' s \<noteq> 0" using mono[OF s] by auto
    have d1: "((\<lambda>c. - (sg * c)) has_real_derivative - sg) (at (x s))"
      using DERIV_minus[OF DERIV_cmult[OF DERIV_ident, of sg "x s"]] by simp
    have d2: "(g has_real_derivative inverse (- (sg * x' s))) (at (- (sg * x s)))"
      using dg[OF s] by (simp add: l_def l'_def)
    have d3: "((\<lambda>c. g (- (sg * c))) has_real_derivative inverse (- (sg * x' s)) * - sg) (at (x s))"
      by (rule DERIV_chain2[OF d2 d1])
    have d4: "(y has_real_derivative y' s) (at (g (- (sg * x s))))" using dya[of s] gs[OF s] by simp
    have "((\<lambda>c. y (g (- (sg * c)))) has_real_derivative y' s * (inverse (- (sg * x' s)) * - sg)) (at (x s))"
      by (rule DERIV_chain2[OF d4 d3])
    moreover have "y' s * (inverse (- (sg * x' s)) * - sg) = y' s / x' s"
      using sg nz by (auto simp: field_simps)
    ultimately show ?thesis by (simp add: xi_def p3[OF s])
  qed
  have p4: "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> x s = c" if c: "sg * x 0 \<le> sg * c" "sg * c \<le> sg * x 1" for c
  proof -
    have cont: "continuous_on {0..1} x"
      using DERIV_isCont[OF dxa] by (auto intro!: continuous_at_imp_continuous_on)
    show ?thesis
    proof (cases "sg = 1")
      case True
      then have "x 0 \<le> c" "c \<le> x 1" using c by simp_all
      from IVT'[OF this _ cont] show ?thesis by auto
    next
      case False
      then have "sg = - 1" using sg by simp
      then have "x 1 \<le> c" "c \<le> x 0" using c by simp_all
      from IVT2'[OF this _ cont] show ?thesis by auto
    qed
  qed
  show thesis by (rule that[OF p1 p2 p3 p4])
qed


section \<open>A band with straight rungs\<close>

text \<open>
  The travel coordinate of a chart is the one that is not lateral. A band
  reuses the record of \<open>Checker\<close>: \<open>top\<close> and \<open>bot\<close> are here the travel
  coordinates of its entry and exit rungs, and the four lists are its two
  arcs. Each fence may be left without the crossing test (\<open>ch\<close>, \<open>cl\<close>): such
  a fence is one the orbit is meant to leave through.
\<close>

definition trv_p :: "bool \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list"
  where "trv_p la u v = (if la then v else u)"

definition lat_p :: "bool \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list"
  where "lat_p la u v = (if la then u else v)"

definition sband_gen ::
    "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> box \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> band \<Rightarrow> bool"
  where "sband_gen d pA pB la sg X ch cl B = (sg * top B < sg * bot B
    \<and> travel_ok d pA pB la sg X
    \<and> arc_in d X (uh B) (vh B) \<and> arc_in d X (ul B) (vl B)
    \<and> pos01 d (smul sg (pder (trv_p la (uh B) (vh B))))
    \<and> pos01 d (smul sg (pder (trv_p la (ul B) (vl B))))
    \<and> (ch \<longrightarrow> pos01 d (smul (sg * (if la then 1 else - 1)) (crs_p pA pB (uh B) (vh B))))
    \<and> (cl \<longrightarrow> pos01 d (smul (- (sg * (if la then 1 else - 1))) (crs_p pA pB (ul B) (vl B))))
    \<and> sg * pev (trv_p la (uh B) (vh B)) 0 \<le> sg * top B
    \<and> sg * bot B \<le> sg * pev (trv_p la (uh B) (vh B)) 1
    \<and> sg * pev (trv_p la (ul B) (vl B)) 0 \<le> sg * top B
    \<and> sg * bot B \<le> sg * pev (trv_p la (ul B) (vl B)) 1)"

definition off_arc ::
    "real list \<Rightarrow> real list \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "off_arc u v a b t0 T \<longleftrightarrow>
    (\<forall>\<tau> s. t0 \<le> \<tau> \<and> \<tau> < T \<and> 0 \<le> s \<and> s \<le> 1 \<longrightarrow> \<not> (a \<tau> = pev u s \<and> b \<tau> = pev v s))"

text \<open>
  Two bands in a row: the rung between them is shared, and on each side the arc
  is the same or the next one, which starts where the first ends, on that rung.
\<close>

definition sarc_link ::
    "bool \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> bool"
  where "sarc_link la u v u' v' c = ((u' = u \<and> v' = v)
    \<or> (pev u 1 = pev u' 0 \<and> pev v 1 = pev v' 0 \<and> pev (trv_p la u v) 1 = c))"

definition sband_link :: "bool \<Rightarrow> band \<Rightarrow> band \<Rightarrow> bool"
  where "sband_link la B B' = (top B' = bot B
    \<and> sarc_link la (uh B) (vh B) (uh B') (vh B') (bot B)
    \<and> sarc_link la (ul B) (vl B) (ul B') (vl B') (bot B))"

text \<open>A run: bands in one chart, each with its box and its two flags.\<close>

datatype scell = SCell (sbx: box) (sbh: bool) (sbl: bool) (sbb: band)

fun srun_ok :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> scell list \<Rightarrow> bool" where
  "srun_ok d pA pB la sg [] = False"
| "srun_ok d pA pB la sg [c] = sband_gen d pA pB la sg (sbx c) (sbh c) (sbl c) (sbb c)"
| "srun_ok d pA pB la sg (c # c' # cs) = (sband_gen d pA pB la sg (sbx c) (sbh c) (sbl c) (sbb c)
    \<and> sband_link la (sbb c) (sbb c') \<and> srun_ok d pA pB la sg (c' # cs))"

text \<open>
  The same check with less work: the tests of an arc that do not depend on the
  box are made once, not once for every band the arc is in.
\<close>

definition sgood ::
    "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool"
  where "sgood d pA pB la sg k c u v = (pos01 d (smul sg (pder (trv_p la u v)))
    \<and> (c \<longrightarrow> pos01 d (smul k (crs_p pA pB u v))))"

definition srest :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> box \<Rightarrow> band \<Rightarrow> bool"
  where "srest d pA pB la sg X B = (sg * top B < sg * bot B
    \<and> travel_ok d pA pB la sg X
    \<and> arc_in d X (uh B) (vh B) \<and> arc_in d X (ul B) (vl B)
    \<and> sg * pev (trv_p la (uh B) (vh B)) 0 \<le> sg * top B
    \<and> sg * bot B \<le> sg * pev (trv_p la (uh B) (vh B)) 1
    \<and> sg * pev (trv_p la (ul B) (vl B)) 0 \<le> sg * top B
    \<and> sg * bot B \<le> sg * pev (trv_p la (ul B) (vl B)) 1)"

lemma sband_split: "sband_gen d pA pB la sg X ch cl B = (srest d pA pB la sg X B
    \<and> sgood d pA pB la sg (sg * (if la then 1 else - 1)) ch (uh B) (vh B)
    \<and> sgood d pA pB la sg (- (sg * (if la then 1 else - 1))) cl (ul B) (vl B))"
  by (auto simp: sband_gen_def srest_def sgood_def)

fun srun_fast :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> scell list \<Rightarrow> bool" where
  "srun_fast d pA pB la sg gh gl [] = False"
| "srun_fast d pA pB la sg gh gl [c] = (srest d pA pB la sg (sbx c) (sbb c)
    \<and> (gh \<or> sgood d pA pB la sg (sg * (if la then 1 else - 1)) (sbh c) (uh (sbb c)) (vh (sbb c)))
    \<and> (gl \<or> sgood d pA pB la sg (- (sg * (if la then 1 else - 1))) (sbl c) (ul (sbb c)) (vl (sbb c))))"
| "srun_fast d pA pB la sg gh gl (c # c' # r) = (srest d pA pB la sg (sbx c) (sbb c)
    \<and> (gh \<or> sgood d pA pB la sg (sg * (if la then 1 else - 1)) (sbh c) (uh (sbb c)) (vh (sbb c)))
    \<and> (gl \<or> sgood d pA pB la sg (- (sg * (if la then 1 else - 1))) (sbl c) (ul (sbb c)) (vl (sbb c)))
    \<and> sband_link la (sbb c) (sbb c')
    \<and> srun_fast d pA pB la sg
        (uh (sbb c') = uh (sbb c) \<and> vh (sbb c') = vh (sbb c) \<and> sbh c' = sbh c)
        (ul (sbb c') = ul (sbb c) \<and> vl (sbb c') = vl (sbb c) \<and> sbl c' = sbl c) (c' # r))"

lemma srun_fast_eq:
  assumes "gh \<Longrightarrow> sgood d pA pB la sg (sg * (if la then 1 else - 1))
      (sbh (hd cs)) (uh (sbb (hd cs))) (vh (sbb (hd cs)))"
    and "gl \<Longrightarrow> sgood d pA pB la sg (- (sg * (if la then 1 else - 1)))
      (sbl (hd cs)) (ul (sbb (hd cs))) (vl (sbb (hd cs)))"
  shows "srun_fast d pA pB la sg gh gl cs = srun_ok d pA pB la sg cs"
  using assms
proof (induction cs arbitrary: gh gl)
  case Nil
  show ?case by simp
next
  case (Cons c cs)
  note IH = Cons.IH and pr = Cons.prems
  show ?case
  proof (cases cs)
    case Nil
    then show ?thesis using pr by (auto simp: sband_split)
  next
    case (Cons c2 cs2)
    show ?thesis
    proof (cases "sband_gen d pA pB la sg (sbx c) (sbh c) (sbl c) (sbb c)")
      case False
      then show ?thesis using pr Cons by (auto simp: sband_split)
    next
      case True
      then have g: "sgood d pA pB la sg (sg * (if la then 1 else - 1)) (sbh c) (uh (sbb c)) (vh (sbb c))"
        "sgood d pA pB la sg (- (sg * (if la then 1 else - 1))) (sbl c) (ul (sbb c)) (vl (sbb c))"
        by (simp_all add: sband_split)
      have "srun_fast d pA pB la sg
          (uh (sbb c2) = uh (sbb c) \<and> vh (sbb c2) = vh (sbb c) \<and> sbh c2 = sbh c)
          (ul (sbb c2) = ul (sbb c) \<and> vl (sbb c2) = vl (sbb c) \<and> sbl c2 = sbl c) cs
          = srun_ok d pA pB la sg cs"
        by (rule IH) (use g Cons in auto)
      then show ?thesis using True Cons by (auto simp: sband_split)
    qed
  qed
qed

lemma srun_ok_code [code]: "srun_ok d pA pB la sg cs = srun_fast d pA pB la sg False False cs"
  by (rule srun_fast_eq[symmetric]) simp_all

lemma off_arc_mono: "off_arc u v a b t0 T \<Longrightarrow> t0 \<le> t0' \<Longrightarrow> T' \<le> T \<Longrightarrow> off_arc u v a b t0' T'"
  by (auto simp: off_arc_def)

lemma pmono_inj:
  assumes m: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> 0 < sg * pev (pder p) s"
    and s: "0 \<le> s" "s \<le> 1" "0 \<le> s'" "s' \<le> 1" and e: "pev p s = pev p s'"
  shows "s = s'"
proof -
  have inc: "sg * pev p x < sg * pev p y" if "0 \<le> x" "x < y" "y \<le> 1" for x y
  proof (rule DERIV_pos_imp_increasing[OF that(2)])
    fix z assume z: "x \<le> z" "z \<le> y"
    have "((\<lambda>x. sg * pev p x) has_real_derivative sg * pev (pder p) z) (at z)"
      by (rule DERIV_cmult[OF pev_pder])
    moreover have "0 < sg * pev (pder p) z" by (rule m) (use that z in auto)
    ultimately show "\<exists>y. ((\<lambda>x. sg * pev p x) has_real_derivative y) (at z) \<and> 0 < y" by blast
  qed
  show ?thesis
  proof (rule ccontr)
    assume "s \<noteq> s'"
    then consider "s < s'" | "s' < s" by linarith
    then show False
    proof cases
      case 1
      from inc[OF s(1) 1 s(4)] e show False by simp
    next
      case 2
      from inc[OF s(3) 2 s(2)] e show False by simp
    qed
  qed
qed

lemma low_list:
  fixes Q :: "'x \<Rightarrow> real \<Rightarrow> bool"
  assumes ex: "\<And>x. x \<in> set xs \<Longrightarrow> \<exists>m. Q x m"
    and mono: "\<And>x m m'. Q x m \<Longrightarrow> m' \<le> m \<Longrightarrow> Q x m'"
  shows "\<exists>m. \<forall>x\<in>set xs. Q x m"
  using ex
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  from Cons.prems[of x] obtain m1 where m1: "Q x m1" by auto
  from Cons.IH Cons.prems obtain m2 where m2: "\<forall>y\<in>set xs. Q y m2" by auto
  show ?case
  proof (intro exI[of _ "min m1 m2"] ballI)
    fix y assume "y \<in> set (x # xs)"
    then show "Q y (min m1 m2)" using m1 m2 mono[of _ _ "min m1 m2"] by auto
  qed
qed

lemma srun_all:
  "srun_ok d pA pB la sg cs \<Longrightarrow> c \<in> set cs
    \<Longrightarrow> sband_gen d pA pB la sg (sbx c) (sbh c) (sbl c) (sbb c)"
proof (induction cs)
  case Nil
  then show ?case by simp
next
  case (Cons x cs)
  then show ?case by (cases cs) auto
qed

lemma srun_prefix:
  "srun_ok d pA pB la sg (ls @ rs) \<Longrightarrow> ls \<noteq> [] \<Longrightarrow> srun_ok d pA pB la sg ls"
proof (induction ls)
  case Nil
  then show ?case by simp
next
  case (Cons x ls)
  note IH = Cons.IH and pr = Cons.prems(1)
  show ?case
  proof (cases ls)
    case Nil
    with pr show ?thesis by (cases rs) simp_all
  next
    case (Cons y ls')
    with pr IH show ?thesis by simp
  qed
qed

text \<open>The exit rungs of a run are in order, strictly.\<close>

lemma srun_bot:
  "srun_ok d pA pB la sg cs \<Longrightarrow> c \<in> set cs
    \<Longrightarrow> c = last cs \<or> sg * bot (sbb c) < sg * bot (sbb (last cs))"
proof (induction cs arbitrary: c)
  case Nil
  then show ?case by simp
next
  case (Cons x cs)
  note IH = Cons.IH and ok = Cons.prems(1) and mem = Cons.prems(2)
  show ?case
  proof (cases cs)
    case Nil
    with mem show ?thesis by simp
  next
    case (Cons x' cs')
    from ok Cons have lk: "sband_link la (sbb x) (sbb x')" and ok': "srun_ok d pA pB la sg cs"
      by simp_all
    have x'in: "x' \<in> set cs" using Cons by simp
    from srun_all[OF ok' x'in] have w: "sg * top (sbb x') < sg * bot (sbb x')"
      by (simp add: sband_gen_def)
    from lk have tb: "top (sbb x') = bot (sbb x)" by (simp add: sband_link_def)
    from IH[OF ok' x'in] have h': "x' = last cs \<or> sg * bot (sbb x') < sg * bot (sbb (last cs))" .
    have lst: "last (x # cs) = last cs" using Cons by simp
    from mem consider "c = x" | "c \<in> set cs" by auto
    then show ?thesis
    proof cases
      case 1
      have "sg * bot (sbb x) < sg * bot (sbb (last cs))" using h' w tb by auto
      then show ?thesis using 1 lst by simp
    next
      case 2
      from IH[OF ok' 2] show ?thesis using lst by simp
    qed
  qed
qed

text \<open>The stretches of a run cover the stretch from its first rung to its last.\<close>

lemma scover:
  "srun_ok d pA pB la sg ls \<Longrightarrow> sg * top (sbb (hd ls)) \<le> sg * x \<Longrightarrow> sg * x \<le> sg * bot (sbb (last ls))
    \<Longrightarrow> \<exists>c\<in>set ls. sg * top (sbb c) \<le> sg * x \<and> sg * x \<le> sg * bot (sbb c)"
proof (induction ls)
  case Nil
  then show ?case by simp
next
  case (Cons c ls)
  note IH = Cons.IH and ok = Cons.prems(1) and lo = Cons.prems(2) and hi = Cons.prems(3)
  show ?case
  proof (cases ls)
    case Nil
    with lo hi show ?thesis by simp
  next
    case (Cons c' ls')
    from ok Cons have lk: "sband_link la (sbb c) (sbb c')" and ok': "srun_ok d pA pB la sg ls"
      by simp_all
    from lk have tb: "top (sbb c') = bot (sbb c)" by (simp add: sband_link_def)
    show ?thesis
    proof (cases "sg * x \<le> sg * bot (sbb c)")
      case True
      with lo show ?thesis by simp
    next
      case False
      then have "sg * top (sbb (hd ls)) \<le> sg * x" using tb Cons by simp
      from IH[OF ok' this] hi Cons show ?thesis by auto
    qed
  qed
qed

lemma pev_ivt:
  assumes sg: "sg = 1 \<or> sg = - 1" and c: "sg * pev p 0 \<le> sg * c" "sg * c \<le> sg * pev p 1"
  shows "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> pev p s = c"
proof -
  have cont: "continuous_on {0..1} (pev p)"
    using pev_cont by (auto intro!: continuous_at_imp_continuous_on)
  show ?thesis
  proof (cases "sg = 1")
    case True
    then have "pev p 0 \<le> c" "c \<le> pev p 1" using c by simp_all
    from IVT'[OF this _ cont] show ?thesis by auto
  next
    case False
    then have "sg = - 1" using sg by simp
    then have "pev p 1 \<le> c" "c \<le> pev p 0" using c by simp_all
    from IVT2'[OF this _ cont] show ?thesis by auto
  qed
qed

text \<open>
  An arc on one side of a straight line. The line goes through $(t_0, l_0)$
  with direction $(dt, dl)$ in the coordinates (travel, lateral); the
  polynomial is $dt\,(l - l_0) - dl\,(t - t_0)$ along the arc.
\<close>

definition side_p ::
    "bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list"
  where "side_p la t0 l0 dt dl u v =
    psub (smul dt (psub (lat_p la u v) [l0])) (smul dl (psub (trv_p la u v) [t0]))"

lemma side_ev: "pev (side_p la t0 l0 dt dl u v) s
    = dt * (pev (lat_p la u v) s - l0) - dl * (pev (trv_p la u v) s - t0)"
  by (simp add: side_p_def)

text \<open>Non-negative on $[0, 1]$: positive, or zero at $0$ and positive after the factor $s$.\<close>

definition nonneg01 :: "nat \<Rightarrow> real list \<Rightarrow> bool"
  where "nonneg01 d h = (pos01 d h \<or> (h \<noteq> [] \<and> hd h = 0 \<and> pos01 d (tl h)))"

lemma nonneg01_sound:
  assumes "nonneg01 d h" "0 \<le> s" "s \<le> 1"
  shows "0 \<le> pev h s"
  using assms(1) unfolding nonneg01_def
proof (elim disjE conjE)
  assume "pos01 d h"
  from pos01_sound[OF this assms(2,3)] show ?thesis by simp
next
  assume ne: "h \<noteq> []" and z: "hd h = 0" and p: "pos01 d (tl h)"
  from ne obtain c h' where h: "h = c # h'" by (cases h) auto
  from pos01_sound[OF p assms(2,3)] h have "0 < pev h' s" by simp
  with z h assms(2) show ?thesis by (simp add: mult_nonneg_nonneg less_imp_le)
qed

definition side_ok ::
    "nat \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool"
  where "side_ok d la e t0 l0 dt dl u v = nonneg01 d (smul e (side_p la t0 l0 dt dl u v))"

text \<open>
  A run with the straight segment it is entered through, from $(p_0, q_0)$ to
  $(p_0 + dp, q_0 + dq)$, and the arc $(u, v)$ it is left through. The leading
  cells are those that have the segment as an arc.
\<close>

definition slead :: "nat \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> scell \<Rightarrow> bool"
  where "slead d la sg p0 q0 dp dq c =
    ((uh (sbb c) = [p0, dp] \<and> vh (sbb c) = [q0, dq]
        \<and> side_ok d la (- sg) (if la then q0 else p0) (if la then p0 else q0)
            (if la then dq else dp) (if la then dp else dq) (ul (sbb c)) (vl (sbb c)))
      \<or> (ul (sbb c) = [p0, dp] \<and> vl (sbb c) = [q0, dq]
        \<and> side_ok d la sg (if la then q0 else p0) (if la then p0 else q0)
            (if la then dq else dp) (if la then dp else dq) (uh (sbb c)) (vh (sbb c))))"

definition on_seg :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> scell \<Rightarrow> bool"
  where "on_seg p0 q0 dp dq c = ((uh (sbb c) = [p0, dp] \<and> vh (sbb c) = [q0, dq])
    \<or> (ul (sbb c) = [p0, dp] \<and> vl (sbb c) = [q0, dq]))"

definition sclose :: "bool \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> band \<Rightarrow> bool"
  where "sclose la u v B = (pev (trv_p la (uh B) (vh B)) 1 = bot B
    \<and> pev (trv_p la (ul B) (vl B)) 1 = bot B
    \<and> pev (uh B) 1 = pev (ul B) 1 \<and> pev (vh B) 1 = pev (vl B) 1
    \<and> ((uh B = u \<and> vh B = v) \<or> (ul B = u \<and> vl B = v)))"

definition sthrough :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> scell list
    \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool"
  where "sthrough d pA pB la sg cs p0 q0 dp dq u v = (srun_ok d pA pB la sg cs
    \<and> takeWhile (on_seg p0 q0 dp dq) cs \<noteq> []
    \<and> list_all (slead d la sg p0 q0 dp dq) (takeWhile (on_seg p0 q0 dp dq) cs)
    \<and> top (sbb (hd (takeWhile (on_seg p0 q0 dp dq) cs))) = (if la then q0 else p0)
    \<and> bot (sbb (last (takeWhile (on_seg p0 q0 dp dq) cs))) = (if la then q0 + dq else p0 + dp)
    \<and> list_all (\<lambda>c. (sbh c \<or> (uh (sbb c) = u \<and> vh (sbb c) = v))
        \<and> (sbl c \<or> (ul (sbb c) = u \<and> vl (sbb c) = v))) cs
    \<and> sclose la u v (sbb (last cs)))"

text \<open>
  Runs in a row: the arc a run is left through is the segment the next is
  entered through, with its two points in either order.
\<close>

datatype srun = SRun (sla: bool) (ssg: real) (scs: "scell list")
  (sp0: real) (sq0: real) (sdp: real) (sdq: real) (su: "real list") (sv: "real list")

definition srun_thr :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> srun \<Rightarrow> bool"
  where "srun_thr d pA pB x =
    sthrough d pA pB (sla x) (ssg x) (scs x) (sp0 x) (sq0 x) (sdp x) (sdq x) (su x) (sv x)"

definition seg_link :: "srun \<Rightarrow> srun \<Rightarrow> bool"
  where "seg_link x y = ((su x = [sp0 y, sdp y] \<and> sv x = [sq0 y, sdq y])
    \<or> (su x = [sp0 y + sdp y, - sdp y] \<and> sv x = [sq0 y + sdq y, - sdq y]))"

fun sladder_ok :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> srun list \<Rightarrow> bool" where
  "sladder_ok d pA pB [] = False"
| "sladder_ok d pA pB [x] = srun_thr d pA pB x"
| "sladder_ok d pA pB (x # y # rs) = (srun_thr d pA pB x \<and> seg_link x y \<and> sladder_ok d pA pB (y # rs))"

lemma rate_hi:
  fixes fa fb u' v' sg :: real
  assumes sg: "sg = 1 \<or> sg = - 1" and m: "0 < sg * (if la then v' else u')"
    and c: "0 < sg * (if la then 1 else - 1) * (u' * fb - v' * fa)"
  shows "(if la then fa else fb) - (if la then u' else v') / (if la then v' else u')
      * (if la then fb else fa) < 0"
proof (cases la)
  case True
  with m c have m': "0 < sg * v'" and c': "0 < sg * (u' * fb - v' * fa)" by simp_all
  then have nz: "v' \<noteq> 0" by auto
  have "0 < (u' * fb - v' * fa) / v'"
    using sg m' c' by (auto simp: zero_less_divide_iff)
  moreover have "fa - u' / v' * fb = - ((u' * fb - v' * fa) / v')" using nz by (simp add: field_simps)
  ultimately show ?thesis using True by simp
next
  case False
  with m c have m': "0 < sg * u'" and c': "0 < sg * (v' * fa - u' * fb)" by (simp_all add: algebra_simps)
  then have nz: "u' \<noteq> 0" by auto
  have "0 < (v' * fa - u' * fb) / u'"
    using sg m' c' by (auto simp: zero_less_divide_iff)
  moreover have "fb - v' / u' * fa = - ((v' * fa - u' * fb) / u')" using nz by (simp add: field_simps)
  ultimately show ?thesis using False by simp
qed

lemma rate_lo:
  fixes fa fb u' v' sg :: real
  assumes sg: "sg = 1 \<or> sg = - 1" and m: "0 < sg * (if la then v' else u')"
    and c: "0 < - (sg * (if la then 1 else - 1)) * (u' * fb - v' * fa)"
  shows "0 < (if la then fa else fb) - (if la then u' else v') / (if la then v' else u')
      * (if la then fb else fa)"
proof (cases la)
  case True
  with m c have m': "0 < sg * v'" and c': "0 < sg * (v' * fa - u' * fb)" by (simp_all add: algebra_simps)
  then have nz: "v' \<noteq> 0" by auto
  have "0 < (v' * fa - u' * fb) / v'"
    using sg m' c' by (auto simp: zero_less_divide_iff)
  moreover have "fa - u' / v' * fb = (v' * fa - u' * fb) / v'" using nz by (simp add: field_simps)
  ultimately show ?thesis using True by simp
next
  case False
  with m c have m': "0 < sg * u'" and c': "0 < sg * (u' * fb - v' * fa)" by (simp_all add: algebra_simps)
  then have nz: "u' \<noteq> 0" by auto
  have "0 < (u' * fb - v' * fa) / u'"
    using sg m' c' by (auto simp: zero_less_divide_iff)
  moreover have "fb - v' / u' * fa = (u' * fb - v' * fa) / u'" using nz by (simp add: field_simps)
  ultimately show ?thesis using False by simp
qed

context model
begin

definition trv :: "bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
  where "trv la p q = (if la then q else p)"

text \<open>The orbit's state with respect to a band: over its stretch and between its two arcs.\<close>

definition sstate :: "bool \<Rightarrow> real \<Rightarrow> band \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "sstate la sg B p q \<longleftrightarrow> sg * top B \<le> sg * trv la p q \<and> sg * trv la p q \<le> sg * bot B
    \<and> (\<exists>sh sl. 0 \<le> sh \<and> sh \<le> 1 \<and> 0 \<le> sl \<and> sl \<le> 1
        \<and> pev (trv_p la (uh B) (vh B)) sh = trv la p q \<and> pev (trv_p la (ul B) (vl B)) sl = trv la p q
        \<and> pev (lat_p la (ul B) (vl B)) sl \<le> lat la p q
        \<and> lat la p q \<le> pev (lat_p la (uh B) (vh B)) sh)"

lemma sstateI:
  assumes "sg * top B \<le> sg * trv la p q" "sg * trv la p q \<le> sg * bot B"
    "0 \<le> sh" "sh \<le> 1" "0 \<le> sl" "sl \<le> 1"
    "pev (trv_p la (uh B) (vh B)) sh = trv la p q" "pev (trv_p la (ul B) (vl B)) sl = trv la p q"
    "pev (lat_p la (ul B) (vl B)) sl \<le> lat la p q" "lat la p q \<le> pev (lat_p la (uh B) (vh B)) sh"
  shows "sstate la sg B p q"
  unfolding sstate_def using assms by blast

lemma on_arc:
  assumes "trv la p q = pev (trv_p la u v) s" "lat la p q = pev (lat_p la u v) s"
  shows "p = pev u s" "q = pev v s"
  using assms by (cases la; simp add: trv_def lat_def trv_p_def lat_p_def)+

theorem sband_sound:
  assumes ok: "sband_gen d pA pB la sg X ch cl B" and orb: "orbit_on {t0..T} a b"
    and st: "sstate la sg B (a t0) (b t0)"
    and ex: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> sg * trv la (a \<tau>) (b \<tau>) \<le> sg * bot B"
    and oh: "ch \<or> off_arc (uh B) (vh B) a b t0 T"
    and ol: "cl \<or> off_arc (ul B) (vl B) a b t0 T"
    and t: "t0 \<le> t" "t \<le> T"
  shows "sstate la sg B (a t) (b t)"
proof -
  define th where "th = trv_p la (uh B) (vh B)"
  define lh where "lh = lat_p la (uh B) (vh B)"
  define tl where "tl = trv_p la (ul B) (vl B)"
  define ll where "ll = lat_p la (ul B) (vl B)"
  from ok have w: "sg * top B < sg * bot B" and tr: "travel_ok d pA pB la sg X"
    and ah: "arc_in d X (uh B) (vh B)" and al: "arc_in d X (ul B) (vl B)"
    and mh: "pos01 d (smul sg (pder th))" and ml: "pos01 d (smul sg (pder tl))"
    and cvh: "sg * pev th 0 \<le> sg * top B" "sg * bot B \<le> sg * pev th 1"
    and cvl: "sg * pev tl 0 \<le> sg * top B" "sg * bot B \<le> sg * pev tl 1"
    by (simp_all add: sband_gen_def th_def tl_def)
  from tr have sg: "sg = 1 \<or> sg = - 1" by (simp add: travel_ok_def)
  have mh': "0 < sg * pev (pder th) s" if "0 \<le> s" "s \<le> 1" for s using pos01_sound[OF mh that] by simp
  have ml': "0 < sg * pev (pder tl) s" if "0 \<le> s" "s \<le> 1" for s using pos01_sound[OF ml that] by simp
  obtain xih xih' where H1: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> xih (pev th s) = pev lh s"
    and H2: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> (xih has_real_derivative xih' (pev th s)) (at (pev th s))"
    and H3: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> xih' (pev th s) = pev (pder lh) s / pev (pder th) s"
    and H4: "\<And>c. sg * pev th 0 \<le> sg * c \<Longrightarrow> sg * c \<le> sg * pev th 1 \<Longrightarrow> \<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> pev th s = c"
    using arc_graph[of "pev th" "pev (pder th)" "pev lh" "pev (pder lh)" sg,
        OF pev_pder pev_pder sg mh' pev_cont pev_cont] by blast
  obtain xil xil' where L1: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> xil (pev tl s) = pev ll s"
    and L2: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> (xil has_real_derivative xil' (pev tl s)) (at (pev tl s))"
    and L3: "\<And>s. 0 \<le> s \<Longrightarrow> s \<le> 1 \<Longrightarrow> xil' (pev tl s) = pev (pder ll) s / pev (pder tl) s"
    and L4: "\<And>c. sg * pev tl 0 \<le> sg * c \<Longrightarrow> sg * c \<le> sg * pev tl 1 \<Longrightarrow> \<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> pev tl s = c"
    using arc_graph[of "pev tl" "pev (pder tl)" "pev ll" "pev (pder ll)" sg,
        OF pev_pder pev_pder sg ml' pev_cont pev_cont] by blast
  have ph: "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> pev th s = c" if "sg * top B \<le> sg * c" "sg * c \<le> sg * bot B" for c
    by (rule H4) (use that cvh in auto)
  have pl: "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> pev tl s = c" if "sg * top B \<le> sg * c" "sg * c \<le> sg * bot B" for c
    by (rule L4) (use that cvl in auto)
  have da: "(a has_real_derivative Fa (a \<tau>) (b \<tau>)) (at \<tau>)"
    and db: "(b has_real_derivative Fb (a \<tau>) (b \<tau>)) (at \<tau>)" if "t0 \<le> \<tau>" "\<tau> \<le> T" for \<tau>
    using orb that by (auto simp: orbit_on_def Fa_def Fb_def)
  have dtr: "((\<lambda>\<tau>. trv la (a \<tau>) (b \<tau>)) has_real_derivative Ftrv la (a \<tau>) (b \<tau>)) (at \<tau>)"
    and dla: "((\<lambda>\<tau>. lat la (a \<tau>) (b \<tau>)) has_real_derivative Flat la (a \<tau>) (b \<tau>)) (at \<tau>)"
    if "t0 \<le> \<tau>" "\<tau> \<le> T" for \<tau>
    using da[OF that] db[OF that] by (cases la; simp add: trv_def lat_def Ftrv_def Flat_def)+
  have res: "sg * top B \<le> sg * trv la (a t) (b t) \<and> xil (trv la (a t) (b t)) \<le> lat la (a t) (b t)
      \<and> lat la (a t) (b t) \<le> xih (trv la (a t) (b t))"
  proof (rule sfunnel[where cx = "\<lambda>\<tau>. trv la (a \<tau>) (b \<tau>)" and cy = "\<lambda>\<tau>. lat la (a \<tau>) (b \<tau>)"
        and fx = "\<lambda>\<tau>. Ftrv la (a \<tau>) (b \<tau>)" and fy = "\<lambda>\<tau>. Flat la (a \<tau>) (b \<tau>)"
        and up = xih and lo = xil and up' = xih' and lo' = xil' and sg = sg
        and ?x0.0 = "top B" and ?x1.0 = "bot B" and ?t0.0 = t0 and T = T,
        OF dtr dla sg _ _ _ _ _ ex _ _ _ t])
    fix x assume x: "sg * top B \<le> sg * x" "sg * x \<le> sg * bot B"
    from ph[OF x] obtain s where s: "0 \<le> s" "s \<le> 1" "pev th s = x" by blast
    from H2[OF s(1,2)] s(3) show "(xih has_real_derivative xih' x) (at x)" by simp
    from pl[OF x] obtain s where s: "0 \<le> s" "s \<le> 1" "pev tl s = x" by blast
    from L2[OF s(1,2)] s(3) show "(xil has_real_derivative xil' x) (at x)" by simp
  next
    from st obtain sh sl where r: "sg * top B \<le> sg * trv la (a t0) (b t0)"
      and s: "0 \<le> sh" "sh \<le> 1" "0 \<le> sl" "sl \<le> 1"
      and e: "pev th sh = trv la (a t0) (b t0)" "pev tl sl = trv la (a t0) (b t0)"
      and o: "pev ll sl \<le> lat la (a t0) (b t0)" "lat la (a t0) (b t0) \<le> pev lh sh"
      by (auto simp: sstate_def th_def tl_def lh_def ll_def)
    show "sg * top B \<le> sg * trv la (a t0) (b t0)" by (rule r)
    show "xil (trv la (a t0) (b t0)) \<le> lat la (a t0) (b t0)" using L1[OF s(3,4)] e o by simp
    show "lat la (a t0) (b t0) \<le> xih (trv la (a t0) (b t0))" using H1[OF s(1,2)] e o by simp
  next
    fix \<tau> assume \<tau>: "t0 \<le> \<tau>" "\<tau> < T" and lo: "sg * top B \<le> sg * trv la (a \<tau>) (b \<tau>)"
      and c: "lat la (a \<tau>) (b \<tau>) = xih (trv la (a \<tau>) (b \<tau>))"
    have hi: "sg * trv la (a \<tau>) (b \<tau>) \<le> sg * bot B" by (rule ex) (use \<tau> in auto)
    from ph[OF lo hi] obtain s where s: "0 \<le> s" "s \<le> 1" "pev th s = trv la (a \<tau>) (b \<tau>)" by blast
    have "lat la (a \<tau>) (b \<tau>) = pev lh s" using c H1[OF s(1,2)] s(3) by simp
    from on_arc[OF s(3)[symmetric, unfolded th_def] this[unfolded lh_def]]
    have eq: "a \<tau> = pev (uh B) s" "b \<tau> = pev (vh B) s" .
    have ch
    proof (rule ccontr)
      assume "\<not> ch"
      with oh have "off_arc (uh B) (vh B) a b t0 T" by simp
      with \<tau> s(1,2) eq show False by (auto simp: off_arc_def)
    qed
    with ok have "pos01 d (smul (sg * (if la then 1 else - 1)) (crs_p pA pB (uh B) (vh B)))"
      by (simp add: sband_gen_def)
    from pos01_sound[OF this s(1,2)]
    have cr: "0 < sg * (if la then 1 else - 1) * (pev (pder (uh B)) s * Fb (a \<tau>) (b \<tau>)
        - pev (pder (vh B)) s * Fa (a \<tau>) (b \<tau>))"
      by (simp add: crs_ev eq)
    have m: "0 < sg * (if la then pev (pder (vh B)) s else pev (pder (uh B)) s)"
      using mh'[OF s(1,2)] by (cases la) (simp_all add: th_def trv_p_def)
    from rate_hi[where la = la and u' = "pev (pder (uh B)) s" and v' = "pev (pder (vh B)) s"
        and fa = "Fa (a \<tau>) (b \<tau>)" and fb = "Fb (a \<tau>) (b \<tau>)", OF sg m cr]
    show "Flat la (a \<tau>) (b \<tau>) - xih' (trv la (a \<tau>) (b \<tau>)) * Ftrv la (a \<tau>) (b \<tau>) < 0"
      using H3[OF s(1,2)] s(3)
      by (cases la) (simp_all add: Flat_def Ftrv_def th_def lh_def trv_p_def lat_p_def)
  next
    fix \<tau> assume \<tau>: "t0 \<le> \<tau>" "\<tau> < T" and lo: "sg * top B \<le> sg * trv la (a \<tau>) (b \<tau>)"
      and c: "lat la (a \<tau>) (b \<tau>) = xil (trv la (a \<tau>) (b \<tau>))"
    have hi: "sg * trv la (a \<tau>) (b \<tau>) \<le> sg * bot B" by (rule ex) (use \<tau> in auto)
    from pl[OF lo hi] obtain s where s: "0 \<le> s" "s \<le> 1" "pev tl s = trv la (a \<tau>) (b \<tau>)" by blast
    have "lat la (a \<tau>) (b \<tau>) = pev ll s" using c L1[OF s(1,2)] s(3) by simp
    from on_arc[OF s(3)[symmetric, unfolded tl_def] this[unfolded ll_def]]
    have eq: "a \<tau> = pev (ul B) s" "b \<tau> = pev (vl B) s" .
    have cl
    proof (rule ccontr)
      assume "\<not> cl"
      with ol have "off_arc (ul B) (vl B) a b t0 T" by simp
      with \<tau> s(1,2) eq show False by (auto simp: off_arc_def)
    qed
    with ok have "pos01 d (smul (- (sg * (if la then 1 else - 1))) (crs_p pA pB (ul B) (vl B)))"
      by (simp add: sband_gen_def)
    from pos01_sound[OF this s(1,2)]
    have cr: "0 < - (sg * (if la then 1 else - 1)) * (pev (pder (ul B)) s * Fb (a \<tau>) (b \<tau>)
        - pev (pder (vl B)) s * Fa (a \<tau>) (b \<tau>))"
      by (simp add: crs_ev eq)
    have m: "0 < sg * (if la then pev (pder (vl B)) s else pev (pder (ul B)) s)"
      using ml'[OF s(1,2)] by (cases la) (simp_all add: tl_def trv_p_def)
    from rate_lo[where la = la and u' = "pev (pder (ul B)) s" and v' = "pev (pder (vl B)) s"
        and fa = "Fa (a \<tau>) (b \<tau>)" and fb = "Fb (a \<tau>) (b \<tau>)", OF sg m cr]
    show "0 < Flat la (a \<tau>) (b \<tau>) - xil' (trv la (a \<tau>) (b \<tau>)) * Ftrv la (a \<tau>) (b \<tau>)"
      using L3[OF s(1,2)] s(3)
      by (cases la) (simp_all add: Flat_def Ftrv_def tl_def ll_def trv_p_def lat_p_def)
  next
    fix \<tau> assume \<tau>: "t0 \<le> \<tau>" "\<tau> < T" and e: "trv la (a \<tau>) (b \<tau>) = top B"
      and y: "xil (top B) \<le> lat la (a \<tau>) (b \<tau>)" "lat la (a \<tau>) (b \<tau>) \<le> xih (top B)"
    from ph[of "top B"] w obtain sh where sh: "0 \<le> sh" "sh \<le> 1" "pev th sh = top B" by auto
    from pl[of "top B"] w obtain sl where sl: "0 \<le> sl" "sl \<le> 1" "pev tl sl = top B" by auto
    from y H1[OF sh(1,2)] L1[OF sl(1,2)] sh(3) sl(3)
    have y': "pev ll sl \<le> lat la (a \<tau>) (b \<tau>)" "lat la (a \<tau>) (b \<tau>) \<le> pev lh sh" by simp_all
    note bh = arc_in_sound[OF ah sh(1,2)] and bl = arc_in_sound[OF al sl(1,2)]
    have "alo X \<le> a \<tau> \<and> a \<tau> \<le> ahi X \<and> blo X \<le> b \<tau> \<and> b \<tau> \<le> bhi X"
      using bh bl y' e sh(3) sl(3)
      by (cases la) (auto simp: trv_def lat_def th_def tl_def lh_def ll_def trv_p_def lat_p_def)
    then show "0 < sg * Ftrv la (a \<tau>) (b \<tau>)" by (intro travel_sound[OF tr]) simp_all
  qed
  have hi: "sg * trv la (a t) (b t) \<le> sg * bot B" by (rule ex[OF t])
  from res have lo: "sg * top B \<le> sg * trv la (a t) (b t)" by simp
  from ph[OF lo hi] obtain sh where sh: "0 \<le> sh" "sh \<le> 1" "pev th sh = trv la (a t) (b t)" by blast
  from pl[OF lo hi] obtain sl where sl: "0 \<le> sl" "sl \<le> 1" "pev tl sl = trv la (a t) (b t)" by blast
  from res H1[OF sh(1,2)] L1[OF sl(1,2)] sh(3) sl(3)
  have "pev ll sl \<le> lat la (a t) (b t)" "lat la (a t) (b t) \<le> pev lh sh" by simp_all
  with lo hi sh sl show ?thesis
    unfolding sstate_def th_def tl_def lh_def ll_def by blast
qed


section \<open>A run of bands\<close>

lemma sstate_box:
  assumes ok: "sband_gen d pA pB la sg X ch cl B" and st: "sstate la sg B p q"
  shows "alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X"
proof -
  from ok have ah: "arc_in d X (uh B) (vh B)" and al: "arc_in d X (ul B) (vl B)"
    by (simp_all add: sband_gen_def)
  from st obtain sh sl where s: "0 \<le> sh" "sh \<le> 1" "0 \<le> sl" "sl \<le> 1"
    and e: "pev (trv_p la (uh B) (vh B)) sh = trv la p q" "pev (trv_p la (ul B) (vl B)) sl = trv la p q"
    and o: "pev (lat_p la (ul B) (vl B)) sl \<le> lat la p q" "lat la p q \<le> pev (lat_p la (uh B) (vh B)) sh"
    by (auto simp: sstate_def)
  note bh = arc_in_sound[OF ah s(1,2)] and bl = arc_in_sound[OF al s(3,4)]
  show ?thesis using bh bl e o
    by (cases la) (auto simp: trv_def lat_def trv_p_def lat_p_def)
qed

lemma sstate_link:
  assumes ok: "sband_gen d pA pB la sg X ch cl B" and ok': "sband_gen d pA pB la sg X' ch' cl' B'"
    and lk: "sband_link la B B'" and st: "sstate la sg B p q" and e: "trv la p q = bot B"
  shows "sstate la sg B' p q"
proof -
  from ok have mh: "pos01 d (smul sg (pder (trv_p la (uh B) (vh B))))"
    and ml: "pos01 d (smul sg (pder (trv_p la (ul B) (vl B))))" by (simp_all add: sband_gen_def)
  have mh': "0 < sg * pev (pder (trv_p la (uh B) (vh B))) s" if "0 \<le> s" "s \<le> 1" for s
    using pos01_sound[OF mh that] by simp
  have ml': "0 < sg * pev (pder (trv_p la (ul B) (vl B))) s" if "0 \<le> s" "s \<le> 1" for s
    using pos01_sound[OF ml that] by simp
  from ok' have w': "sg * top B' < sg * bot B'" by (simp add: sband_gen_def)
  from lk have tb: "top B' = bot B"
    and lh: "sarc_link la (uh B) (vh B) (uh B') (vh B') (bot B)"
    and ll: "sarc_link la (ul B) (vl B) (ul B') (vl B') (bot B)" by (simp_all add: sband_link_def)
  from st obtain sh sl where s: "0 \<le> sh" "sh \<le> 1" "0 \<le> sl" "sl \<le> 1"
    and eh: "pev (trv_p la (uh B) (vh B)) sh = trv la p q"
    and el: "pev (trv_p la (ul B) (vl B)) sl = trv la p q"
    and ol: "pev (lat_p la (ul B) (vl B)) sl \<le> lat la p q"
    and oh: "lat la p q \<le> pev (lat_p la (uh B) (vh B)) sh"
    by (auto simp: sstate_def)
  have H: "\<exists>s'. 0 \<le> s' \<and> s' \<le> 1 \<and> pev (trv_p la (uh B') (vh B')) s' = trv la p q
      \<and> lat la p q \<le> pev (lat_p la (uh B') (vh B')) s'"
    using lh unfolding sarc_link_def
  proof (elim disjE conjE)
    assume "uh B' = uh B" "vh B' = vh B"
    then show ?thesis using s eh oh by auto
  next
    assume j: "pev (uh B) 1 = pev (uh B') 0" "pev (vh B) 1 = pev (vh B') 0"
      and c: "pev (trv_p la (uh B) (vh B)) 1 = bot B"
    have "sh = 1" by (rule pmono_inj[OF mh' s(1,2)]) (use eh e c in auto)
    with oh j c e show ?thesis
      by (intro exI[of _ 0]) (cases la; simp add: trv_p_def lat_p_def)
  qed
  have Lo: "\<exists>s'. 0 \<le> s' \<and> s' \<le> 1 \<and> pev (trv_p la (ul B') (vl B')) s' = trv la p q
      \<and> pev (lat_p la (ul B') (vl B')) s' \<le> lat la p q"
    using ll unfolding sarc_link_def
  proof (elim disjE conjE)
    assume "ul B' = ul B" "vl B' = vl B"
    then show ?thesis using s el ol by auto
  next
    assume j: "pev (ul B) 1 = pev (ul B') 0" "pev (vl B) 1 = pev (vl B') 0"
      and c: "pev (trv_p la (ul B) (vl B)) 1 = bot B"
    have "sl = 1" by (rule pmono_inj[OF ml' s(3,4)]) (use el e c in auto)
    with ol j c e show ?thesis
      by (intro exI[of _ 0]) (cases la; simp add: trv_p_def lat_p_def)
  qed
  from H Lo w' tb e show ?thesis unfolding sstate_def by (auto simp: less_imp_le)
qed

text \<open>
  An orbit that is in one of the bands of a run stays in the bands of the run
  for as long as it has not passed the exit rung of the last one, provided it
  is not on a fence that was left without the crossing test.
\<close>

theorem srun_sound:
  assumes ok: "srun_ok d pA pB la sg cs" and orb: "orbit_on {t0..T} a b"
    and st: "\<exists>c\<in>set cs. sstate la sg (sbb c) (a t0) (b t0)"
    and ex: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> T \<Longrightarrow> sg * trv la (a \<tau>) (b \<tau>) \<le> sg * bot (sbb (last cs))"
    and off: "\<And>c. c \<in> set cs \<Longrightarrow> (sbh c \<or> off_arc (uh (sbb c)) (vh (sbb c)) a b t0 T)
      \<and> (sbl c \<or> off_arc (ul (sbb c)) (vl (sbb c)) a b t0 T)"
    and t: "t0 \<le> t" "t \<le> T"
  shows "\<exists>c\<in>set cs. sstate la sg (sbb c) (a t) (b t)"
  using ok orb st ex off t
proof (induction cs arbitrary: t0)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  note IH = Cons.IH and ok = Cons.prems(1) and orb = Cons.prems(2) and st = Cons.prems(3)
    and ex = Cons.prems(4) and off = Cons.prems(5) and t = Cons.prems(6,7)
  have okc: "sband_gen d pA pB la sg (sbx c) (sbh c) (sbl c) (sbb c)" using ok by (cases cs) simp_all
  then have sg: "sg = 1 \<or> sg = - 1" by (simp add: sband_gen_def travel_ok_def)
  from off[of c] have offc: "sbh c \<or> off_arc (uh (sbb c)) (vh (sbb c)) a b t0 T"
    "sbl c \<or> off_arc (ul (sbb c)) (vl (sbb c)) a b t0 T" by simp_all
  show ?case
  proof (cases "sstate la sg (sbb c) (a t0) (b t0)")
    case stc: True
    show ?thesis
    proof (cases cs)
      case Nil
      have "sstate la sg (sbb c) (a t) (b t)"
        by (rule sband_sound[OF okc orb stc _ offc t]) (use ex Nil in auto)
      then show ?thesis by simp
    next
      case (Cons c' cs')
      from ok Cons have lk: "sband_link la (sbb c) (sbb c')" and ok': "srun_ok d pA pB la sg cs"
        by simp_all
      have okc': "sband_gen d pA pB la sg (sbx c') (sbh c') (sbl c') (sbb c')"
        using ok' Cons by (cases cs') simp_all
      define f where "f = (\<lambda>\<tau>. sg * trv la (a \<tau>) (b \<tau>))"
      define y where "y = sg * bot (sbb c)"
      have da: "(a has_real_derivative Fa (a \<tau>) (b \<tau>)) (at \<tau>)"
        and db: "(b has_real_derivative Fb (a \<tau>) (b \<tau>)) (at \<tau>)" if "t0 \<le> \<tau>" "\<tau> \<le> T" for \<tau>
        using orb that by (auto simp: orbit_on_def Fa_def Fb_def)
      have cont: "isCont f \<tau>" if "t0 \<le> \<tau>" "\<tau> \<le> T" for \<tau>
        unfolding f_def trv_def
        using DERIV_isCont[OF da[OF that]] DERIV_isCont[OF db[OF that]] by (cases la) simp_all
      show ?thesis
      proof (cases "\<forall>\<tau>. t0 \<le> \<tau> \<and> \<tau> \<le> t \<longrightarrow> f \<tau> \<le> y")
        case True
        have o: "orbit_on {t0..t} a b" by (rule orbit_on_subset[OF orb]) (use t in auto)
        have oc: "sbh c \<or> off_arc (uh (sbb c)) (vh (sbb c)) a b t0 t"
          "sbl c \<or> off_arc (ul (sbb c)) (vl (sbb c)) a b t0 t"
          using offc off_arc_mono[OF _ order_refl t(2)] by auto
        have "sstate la sg (sbb c) (a t) (b t)"
          by (rule sband_sound[OF okc o stc _ oc]) (use True t in \<open>auto simp: f_def y_def\<close>)
        then show ?thesis by simp
      next
        case False
        then obtain \<tau>0 where \<tau>0: "t0 \<le> \<tau>0" "\<tau>0 \<le> t" "y < f \<tau>0" by auto
        from stc have f0: "f t0 \<le> y" by (simp add: sstate_def f_def y_def)
        have "\<exists>\<tau>. t0 \<le> \<tau> \<and> \<tau> \<le> \<tau>0 \<and> f \<tau> = y \<and> (\<forall>z. t0 \<le> z \<and> z \<le> \<tau> \<longrightarrow> f z \<le> y)"
          by (rule first_hit) (use cont \<tau>0 t f0 in auto)
        then obtain \<tau>1 where \<tau>1: "t0 \<le> \<tau>1" "\<tau>1 \<le> \<tau>0" "f \<tau>1 = y"
          and bel: "\<And>z. t0 \<le> z \<Longrightarrow> z \<le> \<tau>1 \<Longrightarrow> f z \<le> y" by blast
        have \<tau>1T: "\<tau>1 \<le> T" using \<tau>1 \<tau>0 t by simp
        have o1: "orbit_on {t0..\<tau>1} a b" by (rule orbit_on_subset[OF orb]) (use \<tau>1T in auto)
        have oc: "sbh c \<or> off_arc (uh (sbb c)) (vh (sbb c)) a b t0 \<tau>1"
          "sbl c \<or> off_arc (ul (sbb c)) (vl (sbb c)) a b t0 \<tau>1"
          using offc off_arc_mono[OF _ order_refl \<tau>1T] by auto
        have s1: "sstate la sg (sbb c) (a \<tau>1) (b \<tau>1)"
          by (rule sband_sound[OF okc o1 stc _ oc]) (use bel \<tau>1 in \<open>auto simp: f_def y_def\<close>)
        from sg have "sg \<noteq> 0" by auto
        with \<tau>1(3) have x1: "trv la (a \<tau>1) (b \<tau>1) = bot (sbb c)" by (simp add: f_def y_def)
        have s2: "sstate la sg (sbb c') (a \<tau>1) (b \<tau>1)" by (rule sstate_link[OF okc okc' lk s1 x1])
        have o2: "orbit_on {\<tau>1..T} a b" by (rule orbit_on_subset[OF orb]) (use \<tau>1 in auto)
        have off2: "(sbh x \<or> off_arc (uh (sbb x)) (vh (sbb x)) a b \<tau>1 T)
            \<and> (sbl x \<or> off_arc (ul (sbb x)) (vl (sbb x)) a b \<tau>1 T)" if "x \<in> set cs" for x
          using off[of x] that off_arc_mono[OF _ \<tau>1(1) order_refl] by auto
        have "\<exists>c''\<in>set cs. sstate la sg (sbb c'') (a t) (b t)"
          by (rule IH[OF ok' o2 _ _ off2]) (use s2 Cons ex \<tau>1 \<tau>0 t in auto)
        then show ?thesis by auto
      qed
    qed
  next
    case False
    with st have st': "\<exists>c'\<in>set cs. sstate la sg (sbb c') (a t0) (b t0)" by auto
    then have ne: "cs \<noteq> []" by auto
    from ok ne have ok': "srun_ok d pA pB la sg cs" by (cases cs) simp_all
    have off2: "(sbh x \<or> off_arc (uh (sbb x)) (vh (sbb x)) a b t0 T)
        \<and> (sbl x \<or> off_arc (ul (sbb x)) (vl (sbb x)) a b t0 T)" if "x \<in> set cs" for x
      using off[of x] that by auto
    have "\<exists>c''\<in>set cs. sstate la sg (sbb c'') (a t) (b t)"
      by (rule IH[OF ok' orb st' _ off2 t]) (use ex ne in auto)
    then show ?thesis by auto
  qed
qed


section \<open>Reaching the last rung\<close>

lemma box_low:
  "\<exists>m. \<forall>p q. alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X \<longrightarrow> m \<le> L p q"
proof (cases "blo X \<le> bhi X")
  case False
  then show ?thesis by (intro exI[of _ 0]) auto
next
  case True
  from poly_bound[OF True, of pA] obtain MA where MA: "\<And>x. blo X \<le> x \<Longrightarrow> x \<le> bhi X \<Longrightarrow> \<bar>pev pA x\<bar> \<le> MA"
    by blast
  from poly_bound[OF True, of pB] obtain MB where MB: "\<And>x. blo X \<le> x \<Longrightarrow> x \<le> bhi X \<Longrightarrow> \<bar>pev pB x\<bar> \<le> MB"
    by blast
  define M where "M = max \<bar>alo X\<bar> \<bar>ahi X\<bar>"
  show ?thesis
  proof (intro exI[of _ "C - 2 * (M * MB) - M * M * MA"] allI impI)
    fix p q assume b: "alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X"
    have pM: "\<bar>p\<bar> \<le> M" using b by (auto simp: M_def)
    have 1: "\<bar>p * pev pB q\<bar> \<le> M * MB" by (rule abs_mult_le[OF pM MB]) (use b in auto)
    have "\<bar>p * p\<bar> \<le> M * M" by (rule abs_mult_le[OF pM pM])
    then have 2: "\<bar>p * p * pev pA q\<bar> \<le> M * M * MA" by (rule abs_mult_le[OF _ MA]) (use b in auto)
    have "L p q = C - 2 * (p * pev pB q) + p * p * pev pA q"
      by (simp add: L_def power2_eq_square)
    with 1 2 show "C - 2 * (M * MB) - M * M * MA \<le> L p q" by linarith
  qed
qed

lemma srun_bounds:
  assumes ok: "srun_ok d pA pB la sg cs"
  shows "\<exists>c m. 0 < c \<and> (\<forall>x\<in>set cs. \<forall>p q. sstate la sg (sbb x) p q
    \<longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m \<le> L p q)"
proof -
  define P where "P = (\<lambda>x c. \<forall>p q. alo (sbx x) \<le> p \<and> p \<le> ahi (sbx x) \<and> blo (sbx x) \<le> q \<and> q \<le> bhi (sbx x)
    \<longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2)"
  define Q where "Q = (\<lambda>x m. \<forall>p q. alo (sbx x) \<le> p \<and> p \<le> ahi (sbx x) \<and> blo (sbx x) \<le> q \<and> q \<le> bhi (sbx x)
    \<longrightarrow> m \<le> L p q)"
  have "\<exists>c>0. \<forall>x\<in>set cs. P x c"
  proof (rule pos_min_list)
    fix x assume "x \<in> set cs"
    from srun_all[OF ok this] have "travel_ok d pA pB la sg (sbx x)" by (simp add: sband_gen_def)
    from travel_bound[OF this] show "\<exists>c>0. P x c" unfolding P_def .
  next
    fix x and c c' :: real assume "P x c" "0 < c'" "c' \<le> c"
    then show "P x c'" unfolding P_def by (meson order_trans)
  qed
  then obtain c where c: "0 < c" "\<And>x. x \<in> set cs \<Longrightarrow> P x c" by blast
  have "\<exists>m. \<forall>x\<in>set cs. Q x m"
  proof (rule low_list)
    fix x show "\<exists>m. Q x m" unfolding Q_def by (rule box_low)
  next
    fix x and m m' :: real assume "Q x m" "m' \<le> m"
    then show "Q x m'" unfolding Q_def by (meson order_trans)
  qed
  then obtain m where m: "\<And>x. x \<in> set cs \<Longrightarrow> Q x m" by blast
  show ?thesis
  proof (rule exI[of _ c], rule exI[of _ m], intro conjI ballI allI impI)
    show "0 < c" by (rule c)
  next
    fix x p q assume x: "x \<in> set cs" and st: "sstate la sg (sbb x) p q"
    from sstate_box[OF srun_all[OF ok x] st]
    have b: "alo (sbx x) \<le> p \<and> p \<le> ahi (sbx x) \<and> blo (sbx x) \<le> q \<and> q \<le> bhi (sbx x)" .
    from c(2)[OF x] b show "c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2" unfolding P_def by blast
    from m[OF x] b show "m \<le> L p q" unfolding Q_def by blast
  qed
qed

text \<open>
  A run is left through its last rung: no orbit stays in it, because the travel
  component of the field has one sign on every box.
\<close>

theorem srun_reach:
  assumes ok: "srun_ok d pA pB la sg cs" and orb: "orbit_on {t0..} a b"
    and st: "\<exists>c\<in>set cs. sstate la sg (sbb c) (a t0) (b t0)"
    and off: "\<And>c T. c \<in> set cs \<Longrightarrow> (sbh c \<or> off_arc (uh (sbb c)) (vh (sbb c)) a b t0 T)
      \<and> (sbl c \<or> off_arc (ul (sbb c)) (vl (sbb c)) a b t0 T)"
  shows "\<exists>T\<ge>t0. trv la (a T) (b T) = bot (sbb (last cs)) \<and> sstate la sg (sbb (last cs)) (a T) (b T)"
proof -
  define f where "f = (\<lambda>\<tau>. sg * trv la (a \<tau>) (b \<tau>))"
  define y where "y = sg * bot (sbb (last cs))"
  from st obtain c0 where c0: "c0 \<in> set cs" "sstate la sg (sbb c0) (a t0) (b t0)" by blast
  from srun_all[OF ok c0(1)] have sg: "sg = 1 \<or> sg = - 1" by (simp add: sband_gen_def travel_ok_def)
  have f0: "f t0 \<le> y"
  proof -
    from c0(2) have "f t0 \<le> sg * bot (sbb c0)" by (simp add: sstate_def f_def)
    moreover from srun_bot[OF ok c0(1)] have "sg * bot (sbb c0) \<le> y" by (auto simp: y_def)
    ultimately show ?thesis by simp
  qed
  have ins: "\<exists>c\<in>set cs. sstate la sg (sbb c) (a t) (b t)"
    if t: "t0 \<le> t" and bel: "\<And>\<tau>. t0 \<le> \<tau> \<Longrightarrow> \<tau> \<le> t \<Longrightarrow> f \<tau> \<le> y" for t
  proof -
    have o: "orbit_on {t0..t} a b" by (rule orbit_on_subset[OF orb]) auto
    show ?thesis
      by (rule srun_sound[OF ok o st _ off t order_refl]) (use bel in \<open>auto simp: f_def y_def\<close>)
  qed
  have "\<exists>T1\<ge>t0. y \<le> f T1"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have lt: "f \<tau> < y" if "t0 \<le> \<tau>" for \<tau> using that by (meson not_le)
    have inside: "\<exists>c\<in>set cs. sstate la sg (sbb c) (a t) (b t)" if "t0 \<le> t" for t
      by (rule ins[OF that]) (use lt in \<open>auto simp: less_imp_le\<close>)
    from srun_bounds[OF ok] obtain c m where c: "0 < c"
      and bd: "\<And>x p q. x \<in> set cs \<Longrightarrow> sstate la sg (sbb x) p q
        \<Longrightarrow> c \<le> (Fa p q)\<^sup>2 + (Fb p q)\<^sup>2 \<and> m \<le> L p q" by blast
    show False
    proof (rule no_stay[OF orb c])
      fix t assume "t0 \<le> t"
      from inside[OF this] obtain x where "x \<in> set cs" "sstate la sg (sbb x) (a t) (b t)" by blast
      from bd[OF this]
      show "c \<le> (Fa (a t) (b t))\<^sup>2 + (Fb (a t) (b t))\<^sup>2" "m \<le> L (a t) (b t)" by simp_all
    qed
  qed
  then obtain T1 where T1: "t0 \<le> T1" "y \<le> f T1" by blast
  have da: "(a has_real_derivative Fa (a \<tau>) (b \<tau>)) (at \<tau>)"
    and db: "(b has_real_derivative Fb (a \<tau>) (b \<tau>)) (at \<tau>)" if "t0 \<le> \<tau>" for \<tau>
    using orb that by (auto simp: orbit_on_def Fa_def Fb_def)
  have cont: "isCont f \<tau>" if "t0 \<le> \<tau>" for \<tau>
    unfolding f_def trv_def
    using DERIV_isCont[OF da[OF that]] DERIV_isCont[OF db[OF that]] by (cases la) simp_all
  have "\<exists>\<tau>. t0 \<le> \<tau> \<and> \<tau> \<le> T1 \<and> f \<tau> = y \<and> (\<forall>z. t0 \<le> z \<and> z \<le> \<tau> \<longrightarrow> f z \<le> y)"
    by (rule first_hit) (use cont T1 f0 in auto)
  then obtain \<tau>1 where \<tau>1: "t0 \<le> \<tau>1" "f \<tau>1 = y"
    and bel: "\<And>z. t0 \<le> z \<Longrightarrow> z \<le> \<tau>1 \<Longrightarrow> f z \<le> y" by blast
  from ins[OF \<tau>1(1) bel] obtain x where x: "x \<in> set cs" "sstate la sg (sbb x) (a \<tau>1) (b \<tau>1)" by blast
  from sg have "sg \<noteq> 0" by auto
  with \<tau>1(2) have e: "trv la (a \<tau>1) (b \<tau>1) = bot (sbb (last cs))" by (simp add: f_def y_def)
  have "x = last cs"
  proof (rule ccontr)
    assume "x \<noteq> last cs"
    with srun_bot[OF ok x(1)] have "sg * bot (sbb x) < y" by (simp add: y_def)
    moreover from x(2) have "f \<tau>1 \<le> sg * bot (sbb x)" by (simp add: sstate_def f_def)
    ultimately show False using \<tau>1(2) by simp
  qed
  with x(2) e \<tau>1(1) show ?thesis by auto
qed


section \<open>Entering a run through a straight segment\<close>

text \<open>
  A band one of whose arcs is the straight segment from $(p_0, q_0)$ to
  $(p_0 + dp, q_0 + dq)$, the other arc lying on its own side of the line
  through the segment. Every point of the segment over the stretch of the band
  is in the band.
\<close>

lemma lead_state:
  assumes ok: "sband_gen d pA pB la sg X ch cl B"
    and ln: "(uh B = [p0, dp] \<and> vh B = [q0, dq]
        \<and> side_ok d la (- sg) (trv la p0 q0) (lat la p0 q0) (trv la dp dq) (lat la dp dq) (ul B) (vl B))
      \<or> (ul B = [p0, dp] \<and> vl B = [q0, dq]
        \<and> side_ok d la sg (trv la p0 q0) (lat la p0 q0) (trv la dp dq) (lat la dp dq) (uh B) (vh B))"
    and r: "0 \<le> r" "r \<le> 1" and P: "p = p0 + r * dp" "q = q0 + r * dq"
    and rg: "sg * top B \<le> sg * trv la p q" "sg * trv la p q \<le> sg * bot B"
  shows "sstate la sg B p q"
proof -
  from ok have tr: "travel_ok d pA pB la sg X"
    and mh: "pos01 d (smul sg (pder (trv_p la (uh B) (vh B))))"
    and ml: "pos01 d (smul sg (pder (trv_p la (ul B) (vl B))))"
    and cvh: "sg * pev (trv_p la (uh B) (vh B)) 0 \<le> sg * top B"
      "sg * bot B \<le> sg * pev (trv_p la (uh B) (vh B)) 1"
    and cvl: "sg * pev (trv_p la (ul B) (vl B)) 0 \<le> sg * top B"
      "sg * bot B \<le> sg * pev (trv_p la (ul B) (vl B)) 1"
    by (simp_all add: sband_gen_def)
  from tr have sg: "sg = 1 \<or> sg = - 1" by (simp add: travel_ok_def)
  have lineT: "pev (trv_p la [p0, dp] [q0, dq]) r = trv la p q"
    and lineL: "pev (lat_p la [p0, dp] [q0, dq]) r = lat la p q"
    by (cases la; simp add: trv_p_def lat_p_def trv_def lat_def P)+
  have tP: "trv la p q = trv la p0 q0 + r * trv la dp dq"
    and lP: "lat la p q = lat la p0 q0 + r * lat la dp dq"
    by (cases la; simp add: trv_def lat_def P)+
  from ln show ?thesis
  proof (elim disjE conjE)
    assume S: "uh B = [p0, dp]" "vh B = [q0, dq]"
      and sd: "side_ok d la (- sg) (trv la p0 q0) (lat la p0 q0) (trv la dp dq) (lat la dp dq) (ul B) (vl B)"
    have dt: "0 < sg * trv la dp dq"
      using pos01_sound[OF mh, of 0] S by (cases la) (simp_all add: trv_p_def trv_def)
    have "sg * pev (trv_p la (ul B) (vl B)) 0 \<le> sg * trv la p q"
      "sg * trv la p q \<le> sg * pev (trv_p la (ul B) (vl B)) 1" using cvl rg by simp_all
    from pev_ivt[OF sg this] obtain sl where sl: "0 \<le> sl" "sl \<le> 1"
      "pev (trv_p la (ul B) (vl B)) sl = trv la p q" by blast
    from nonneg01_sound[OF sd[unfolded side_ok_def] sl(1,2)]
    have h: "0 \<le> - sg * (trv la dp dq * (pev (lat_p la (ul B) (vl B)) sl - lat la p0 q0)
        - lat la dp dq * (pev (trv_p la (ul B) (vl B)) sl - trv la p0 q0))"
      by (simp add: side_ev)
    have "(sg * trv la dp dq) * (lat la p q - pev (lat_p la (ul B) (vl B)) sl)
        = - sg * (trv la dp dq * (pev (lat_p la (ul B) (vl B)) sl - lat la p0 q0)
        - lat la dp dq * (pev (trv_p la (ul B) (vl B)) sl - trv la p0 q0))"
      by (simp add: sl(3) tP lP algebra_simps)
    with h have "0 \<le> (sg * trv la dp dq) * (lat la p q - pev (lat_p la (ul B) (vl B)) sl)" by simp
    with dt have le: "pev (lat_p la (ul B) (vl B)) sl \<le> lat la p q" by (simp add: zero_le_mult_iff)
    show ?thesis
      by (rule sstateI[OF rg r sl(1,2)]) (use S lineT lineL sl(3) le in simp_all)
  next
    assume S: "ul B = [p0, dp]" "vl B = [q0, dq]"
      and sd: "side_ok d la sg (trv la p0 q0) (lat la p0 q0) (trv la dp dq) (lat la dp dq) (uh B) (vh B)"
    have dt: "0 < sg * trv la dp dq"
      using pos01_sound[OF ml, of 0] S by (cases la) (simp_all add: trv_p_def trv_def)
    have "sg * pev (trv_p la (uh B) (vh B)) 0 \<le> sg * trv la p q"
      "sg * trv la p q \<le> sg * pev (trv_p la (uh B) (vh B)) 1" using cvh rg by simp_all
    from pev_ivt[OF sg this] obtain sh where sh: "0 \<le> sh" "sh \<le> 1"
      "pev (trv_p la (uh B) (vh B)) sh = trv la p q" by blast
    from nonneg01_sound[OF sd[unfolded side_ok_def] sh(1,2)]
    have h: "0 \<le> sg * (trv la dp dq * (pev (lat_p la (uh B) (vh B)) sh - lat la p0 q0)
        - lat la dp dq * (pev (trv_p la (uh B) (vh B)) sh - trv la p0 q0))"
      by (simp add: side_ev)
    have eq: "(sg * trv la dp dq) * (pev (lat_p la (uh B) (vh B)) sh - lat la p q)
        = sg * (trv la dp dq * (pev (lat_p la (uh B) (vh B)) sh - lat la p0 q0)
        - lat la dp dq * (pev (trv_p la (uh B) (vh B)) sh - trv la p0 q0))"
      by (simp add: sh(3) tP lP algebra_simps)
    have "0 \<le> (sg * trv la dp dq) * (pev (lat_p la (uh B) (vh B)) sh - lat la p q)"
      unfolding eq by (rule h)
    with dt have le: "lat la p q \<le> pev (lat_p la (uh B) (vh B)) sh" by (simp add: zero_le_mult_iff)
    show ?thesis
      by (rule sstateI[OF rg sh(1,2) r]) (use S lineT lineL sh(3) le in simp_all)
  qed
qed

theorem srun_enter:
  assumes ok: "srun_ok d pA pB la sg (ls @ rs)" and ne: "ls \<noteq> []"
    and lead: "\<And>c. c \<in> set ls \<Longrightarrow> (uh (sbb c) = [p0, dp] \<and> vh (sbb c) = [q0, dq]
        \<and> side_ok d la (- sg) (trv la p0 q0) (lat la p0 q0) (trv la dp dq) (lat la dp dq)
            (ul (sbb c)) (vl (sbb c)))
      \<or> (ul (sbb c) = [p0, dp] \<and> vl (sbb c) = [q0, dq]
        \<and> side_ok d la sg (trv la p0 q0) (lat la p0 q0) (trv la dp dq) (lat la dp dq)
            (uh (sbb c)) (vh (sbb c)))"
    and ends: "top (sbb (hd ls)) = trv la p0 q0" "bot (sbb (last ls)) = trv la (p0 + dp) (q0 + dq)"
    and r: "0 \<le> r" "r \<le> 1"
  shows "\<exists>c\<in>set (ls @ rs). sstate la sg (sbb c) (p0 + r * dp) (q0 + r * dq)"
proof -
  from srun_prefix[OF ok ne] have okl: "srun_ok d pA pB la sg ls" .
  have gen: "sband_gen d pA pB la sg (sbx c) (sbh c) (sbl c) (sbb c)" if "c \<in> set ls" for c
    by (rule srun_all[OF okl that])
  have hdin: "hd ls \<in> set ls" using ne by simp
  from gen[OF hdin] have mh: "pos01 d (smul sg (pder (trv_p la (uh (sbb (hd ls))) (vh (sbb (hd ls))))))"
    and ml: "pos01 d (smul sg (pder (trv_p la (ul (sbb (hd ls))) (vl (sbb (hd ls))))))"
    by (simp_all add: sband_gen_def)
  have dt: "0 < sg * trv la dp dq"
    using lead[OF hdin] pos01_sound[OF mh, of 0] pos01_sound[OF ml, of 0]
    by (cases la) (auto simp: trv_p_def trv_def)
  define x where "x = trv la (p0 + r * dp) (q0 + r * dq)"
  have xe: "x = trv la p0 q0 + r * trv la dp dq" by (cases la) (simp_all add: x_def trv_def)
  have e1: "trv la (p0 + dp) (q0 + dq) = trv la p0 q0 + trv la dp dq" by (cases la) (simp_all add: trv_def)
  have "0 \<le> r * (sg * trv la dp dq)" using r(1) dt by (simp add: mult_nonneg_nonneg less_imp_le)
  then have lo: "sg * top (sbb (hd ls)) \<le> sg * x" by (simp add: ends xe algebra_simps)
  have hi: "sg * x \<le> sg * bot (sbb (last ls))"
  proof -
    have "0 \<le> (1 - r) * (sg * trv la dp dq)" using r(2) dt by (simp add: mult_nonneg_nonneg less_imp_le)
    then have "r * (sg * trv la dp dq) \<le> sg * trv la dp dq" by (simp add: algebra_simps)
    moreover have "sg * x = sg * trv la p0 q0 + r * (sg * trv la dp dq)" by (simp add: xe algebra_simps)
    moreover have "sg * bot (sbb (last ls)) = sg * trv la p0 q0 + sg * trv la dp dq"
      by (simp add: ends(2) e1 distrib_left)
    ultimately show ?thesis by simp
  qed
  from scover[OF okl lo hi] obtain c where c: "c \<in> set ls" "sg * top (sbb c) \<le> sg * x"
    "sg * x \<le> sg * bot (sbb c)" by blast
  have "sstate la sg (sbb c) (p0 + r * dp) (q0 + r * dq)"
    by (rule lead_state[OF gen[OF c(1)] lead[OF c(1)] r refl refl]) (use c in \<open>simp_all add: x_def\<close>)
  with c(1) show ?thesis by auto
qed


section \<open>Leaving a run through an arc\<close>

text \<open>
  The fences without a crossing test are all the one arc $(u, v)$, and the two
  arcs of the last band end at one point, on its exit rung. Then an orbit that
  is in the run meets the arc.
\<close>

theorem srun_exit:
  assumes ok: "srun_ok d pA pB la sg cs" and orb: "orbit_on {t0..} a b"
    and st: "\<exists>c\<in>set cs. sstate la sg (sbb c) (a t0) (b t0)"
    and fl: "\<And>c. c \<in> set cs \<Longrightarrow> (sbh c \<or> (uh (sbb c) = u \<and> vh (sbb c) = v))
      \<and> (sbl c \<or> (ul (sbb c) = u \<and> vl (sbb c) = v))"
    and cl1: "pev (trv_p la (uh (sbb (last cs))) (vh (sbb (last cs)))) 1 = bot (sbb (last cs))"
    and cl2: "pev (trv_p la (ul (sbb (last cs))) (vl (sbb (last cs)))) 1 = bot (sbb (last cs))"
    and cl3: "pev (uh (sbb (last cs))) 1 = pev (ul (sbb (last cs))) 1"
      "pev (vh (sbb (last cs))) 1 = pev (vl (sbb (last cs))) 1"
    and cl4: "(uh (sbb (last cs)) = u \<and> vh (sbb (last cs)) = v)
      \<or> (ul (sbb (last cs)) = u \<and> vl (sbb (last cs)) = v)"
  shows "\<exists>T\<ge>t0. \<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> a T = pev u s \<and> b T = pev v s"
proof (rule ccontr)
  assume n: "\<not> ?thesis"
  define B where "B = sbb (last cs)"
  have offu: "off_arc u v a b t0 T" for T using n unfolding off_arc_def by blast
  have off: "(sbh c \<or> off_arc (uh (sbb c)) (vh (sbb c)) a b t0 T)
      \<and> (sbl c \<or> off_arc (ul (sbb c)) (vl (sbb c)) a b t0 T)" if "c \<in> set cs" for c T
    using fl[OF that] offu[of T] by auto
  from srun_reach[OF ok orb st off] obtain T where T: "t0 \<le> T" "trv la (a T) (b T) = bot B"
    "sstate la sg B (a T) (b T)" unfolding B_def by blast
  from st have "cs \<noteq> []" by auto
  then have lastin: "last cs \<in> set cs" by simp
  from srun_all[OF ok lastin] have mh: "pos01 d (smul sg (pder (trv_p la (uh B) (vh B))))"
    and ml: "pos01 d (smul sg (pder (trv_p la (ul B) (vl B))))" by (simp_all add: sband_gen_def B_def)
  have mh': "0 < sg * pev (pder (trv_p la (uh B) (vh B))) s" if "0 \<le> s" "s \<le> 1" for s
    using pos01_sound[OF mh that] by simp
  have ml': "0 < sg * pev (pder (trv_p la (ul B) (vl B))) s" if "0 \<le> s" "s \<le> 1" for s
    using pos01_sound[OF ml that] by simp
  from T(3) obtain sh sl where s: "0 \<le> sh" "sh \<le> 1" "0 \<le> sl" "sl \<le> 1"
    and eh: "pev (trv_p la (uh B) (vh B)) sh = trv la (a T) (b T)"
    and el: "pev (trv_p la (ul B) (vl B)) sl = trv la (a T) (b T)"
    and ol: "pev (lat_p la (ul B) (vl B)) sl \<le> lat la (a T) (b T)"
    and oh: "lat la (a T) (b T) \<le> pev (lat_p la (uh B) (vh B)) sh"
    by (auto simp: sstate_def)
  have sh1: "sh = 1" by (rule pmono_inj[OF mh' s(1,2)]) (use eh T(2) cl1 in \<open>auto simp: B_def\<close>)
  have sl1: "sl = 1" by (rule pmono_inj[OF ml' s(3,4)]) (use el T(2) cl2 in \<open>auto simp: B_def\<close>)
  have same: "pev (lat_p la (ul B) (vl B)) 1 = pev (lat_p la (uh B) (vh B)) 1"
    using cl3 by (cases la) (simp_all add: lat_p_def B_def)
  from ol oh sh1 sl1 same have lt: "lat la (a T) (b T) = pev (lat_p la (uh B) (vh B)) 1" by simp
  from eh sh1 have tt: "trv la (a T) (b T) = pev (trv_p la (uh B) (vh B)) 1" by simp
  from on_arc[OF tt lt] have pt: "a T = pev (uh B) 1" "b T = pev (vh B) 1" .
  from cl4 cl3 pt have "a T = pev u 1 \<and> b T = pev v 1" by (auto simp: B_def)
  with n T(1) show False by (auto intro: exI[of _ T] exI[of _ 1])
qed


section \<open>Through a run, and through runs in a row\<close>

theorem sthrough_sound:
  assumes ok: "sthrough d pA pB la sg cs p0 q0 dp dq u v" and orb: "orbit_on {t0..} a b"
    and r: "0 \<le> r" "r \<le> 1" and on: "a t0 = p0 + r * dp" "b t0 = q0 + r * dq"
  shows "\<exists>T\<ge>t0. \<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> a T = pev u s \<and> b T = pev v s"
proof -
  define ls where "ls = takeWhile (on_seg p0 q0 dp dq) cs"
  define rs where "rs = dropWhile (on_seg p0 q0 dp dq) cs"
  have cs: "cs = ls @ rs" by (simp add: ls_def rs_def)
  from ok have run: "srun_ok d pA pB la sg cs" and ne: "ls \<noteq> []"
    and la': "list_all (slead d la sg p0 q0 dp dq) ls"
    and e1: "top (sbb (hd ls)) = (if la then q0 else p0)"
    and e2: "bot (sbb (last ls)) = (if la then q0 + dq else p0 + dp)"
    and fl: "list_all (\<lambda>c. (sbh c \<or> (uh (sbb c) = u \<and> vh (sbb c) = v))
        \<and> (sbl c \<or> (ul (sbb c) = u \<and> vl (sbb c) = v))) cs"
    and cl: "sclose la u v (sbb (last cs))"
    by (simp_all add: sthrough_def ls_def)
  have run': "srun_ok d pA pB la sg (ls @ rs)" using run cs by simp
  have lead: "(uh (sbb c) = [p0, dp] \<and> vh (sbb c) = [q0, dq]
        \<and> side_ok d la (- sg) (trv la p0 q0) (lat la p0 q0) (trv la dp dq) (lat la dp dq)
            (ul (sbb c)) (vl (sbb c)))
      \<or> (ul (sbb c) = [p0, dp] \<and> vl (sbb c) = [q0, dq]
        \<and> side_ok d la sg (trv la p0 q0) (lat la p0 q0) (trv la dp dq) (lat la dp dq)
            (uh (sbb c)) (vh (sbb c)))" if "c \<in> set ls" for c
    using la' that by (simp add: list_all_iff slead_def trv_def lat_def)
  have t1: "top (sbb (hd ls)) = trv la p0 q0" using e1 by (simp add: trv_def)
  have t2: "bot (sbb (last ls)) = trv la (p0 + dp) (q0 + dq)" using e2 by (simp add: trv_def)
  from srun_enter[OF run' ne lead t1 t2 r]
  have st: "\<exists>c\<in>set cs. sstate la sg (sbb c) (a t0) (b t0)" using cs on by simp
  from cl have c1: "pev (trv_p la (uh (sbb (last cs))) (vh (sbb (last cs)))) 1 = bot (sbb (last cs))"
    and c2: "pev (trv_p la (ul (sbb (last cs))) (vl (sbb (last cs)))) 1 = bot (sbb (last cs))"
    and c3: "pev (uh (sbb (last cs))) 1 = pev (ul (sbb (last cs))) 1"
      "pev (vh (sbb (last cs))) 1 = pev (vl (sbb (last cs))) 1"
    and c4: "(uh (sbb (last cs)) = u \<and> vh (sbb (last cs)) = v)
      \<or> (ul (sbb (last cs)) = u \<and> vl (sbb (last cs)) = v)"
    by (simp_all add: sclose_def)
  have fl': "(sbh c \<or> (uh (sbb c) = u \<and> vh (sbb c) = v)) \<and> (sbl c \<or> (ul (sbb c) = u \<and> vl (sbb c) = v))"
    if "c \<in> set cs" for c using fl that by (simp add: list_all_iff)
  show ?thesis by (rule srun_exit[OF run orb st fl' c1 c2 c3 c4])
qed

lemma sladder_append:
  "sladder_ok d pA pB xs \<Longrightarrow> sladder_ok d pA pB ys \<Longrightarrow> seg_link (last xs) (hd ys)
    \<Longrightarrow> sladder_ok d pA pB (xs @ ys)"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  note IH = Cons.IH and px = Cons.prems(1) and py = Cons.prems(2) and lk = Cons.prems(3)
  from py obtain y ys' where ys: "ys = y # ys'" by (cases ys) auto
  show ?case
  proof (cases xs)
    case Nil
    with px py lk ys show ?thesis by simp
  next
    case (Cons x' xs')
    with px have "srun_thr d pA pB x" "seg_link x x'" "sladder_ok d pA pB xs" by simp_all
    moreover have "sladder_ok d pA pB (xs @ ys)" by (rule IH) (use \<open>sladder_ok d pA pB xs\<close> py lk Cons in auto)
    ultimately show ?thesis using Cons by simp
  qed
qed

theorem sladder_sound:
  assumes "sladder_ok d pA pB rs" "orbit_on {t0..} a b" "0 \<le> r" "r \<le> 1"
    "a t0 = sp0 (hd rs) + r * sdp (hd rs)" "b t0 = sq0 (hd rs) + r * sdq (hd rs)"
  shows "\<exists>T\<ge>t0. \<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> a T = pev (su (last rs)) s \<and> b T = pev (sv (last rs)) s"
  using assms
proof (induction rs arbitrary: t0 r)
  case Nil
  then show ?case by simp
next
  case (Cons x rs)
  note IH = Cons.IH and ok = Cons.prems(1) and orb = Cons.prems(2) and r = Cons.prems(3,4)
    and on = Cons.prems(5,6)
  have thr: "sthrough d pA pB (sla x) (ssg x) (scs x) (sp0 x) (sq0 x) (sdp x) (sdq x) (su x) (sv x)"
    using ok by (cases rs) (simp_all add: srun_thr_def)
  from on have on': "a t0 = sp0 x + r * sdp x" "b t0 = sq0 x + r * sdq x" by simp_all
  from sthrough_sound[OF thr orb r on'] obtain T s where T: "t0 \<le> T" and s: "0 \<le> s" "s \<le> 1"
    and at: "a T = pev (su x) s" "b T = pev (sv x) s" by blast
  show ?case
  proof (cases rs)
    case Nil
    with T s at show ?thesis by auto
  next
    case (Cons y rs')
    from ok Cons have lk: "seg_link x y" and ok': "sladder_ok d pA pB rs" by simp_all
    have o: "orbit_on {T..} a b" by (rule orbit_on_subset[OF orb]) (use T in auto)
    from lk have "\<exists>r'. 0 \<le> r' \<and> r' \<le> 1 \<and> a T = sp0 y + r' * sdp y \<and> b T = sq0 y + r' * sdq y"
      unfolding seg_link_def
    proof (elim disjE conjE)
      assume "su x = [sp0 y, sdp y]" "sv x = [sq0 y, sdq y]"
      with at s show ?thesis by (intro exI[of _ s]) simp
    next
      assume "su x = [sp0 y + sdp y, - sdp y]" "sv x = [sq0 y + sdq y, - sdq y]"
      with at s show ?thesis by (intro exI[of _ "1 - s"]) (simp add: algebra_simps)
    qed
    then obtain r' where r': "0 \<le> r'" "r' \<le> 1" and on2: "a T = sp0 (hd rs) + r' * sdp (hd rs)"
      "b T = sq0 (hd rs) + r' * sdq (hd rs)" using Cons by auto
    from IH[OF ok' o r' on2] obtain T' s' where T': "T \<le> T'" and s': "0 \<le> s'" "s' \<le> 1"
      and at': "a T' = pev (su (last rs)) s'" "b T' = pev (sv (last rs)) s'" by blast
    have "t0 \<le> T'" using T T' by simp
    moreover have "last (x # rs) = last rs" using Cons by simp
    ultimately show ?thesis using s' at' by auto
  qed
qed

text \<open>The last run handed to a chain of graph cells: its exit segment lies in the first cell.\<close>

theorem sladder_graph:
  assumes sl: "sladder_ok d pA pB rs" and seg: "su (last rs) = [e0, de]" "sv (last rs) = [f0, df]"
    and ch: "gchain_free d' pA pB gs" and ed: "gedge d' (fst (hd gs)) e0 f0 (e0 + de) (f0 + df)"
    and orb: "orbit_on {t0..} a b" and r: "0 \<le> r" "r \<le> 1"
    and on: "a t0 = sp0 (hd rs) + r * sdp (hd rs)" "b t0 = sq0 (hd rs) + r * sdq (hd rs)"
  shows "\<exists>T\<ge>t0. gsg (fst (last gs)) * (gx0 (fst (last gs)) + gw (fst (last gs)))
    < gsg (fst (last gs)) * gcx (fst (last gs)) (a T) (b T)"
proof -
  from sladder_sound[OF sl orb r on] seg obtain T1 s where T1: "t0 \<le> T1" and s: "0 \<le> s" "s \<le> 1"
    and at: "a T1 = e0 + s * de" "b T1 = f0 + s * df" by auto
  have o: "orbit_on {T1..} a b" by (rule orbit_on_subset[OF orb]) (use T1 in auto)
  have "\<exists>T\<ge>T1. gsg (fst (last gs)) * (gx0 (fst (last gs)) + gw (fst (last gs)))
      < gsg (fst (last gs)) * gcx (fst (last gs)) (a T) (b T)"
    by (rule gedge_reach[OF ch ed o s]) (simp_all add: at)
  with T1 show ?thesis by (meson order_trans)
qed

end

end
