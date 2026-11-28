theory Inward_Tail
  imports Downhill_Escape
begin

text \<open>
  On a ray where the backbone loss increases outwards, the transverse
  contribution to the longitudinal velocity cancels in the derivative of
  the primitive of $4 A/A'$ minus $a^2$. This gives a bound on every
  below-roof excursion, including orbits initially far from the backbone.
\<close>

definition inward_tail_ok where
  "inward_tail_ok A B r \<longleftrightarrow>
    ray_pos (pder A) r 1 \<and> ray_pos (psub (smul 4 A) (pder A)) r 1 \<and>
    ray_pos (padd A (smul 2 B)) r 1 \<and> ray_pos (psub A (smul 2 B)) r 1 \<and>
    ray_pos (pmul B (escape_N A B)) r 1"

lemma ray_pos_on_right:
  assumes "ray_pos p r 1" "r \<le> y"
  shows "0 < pev p y"
  using ray_pos_sound[OF assms(1), of "y-r"] assms(2) by simp

context model
begin

lemma inward_tail_excursion:
  assumes signs: "inward_tail_ok pA pB r"
    and run: "orbit_on {s..t} a b" and st: "s \<le> t"
    and ray: "\<And>u. u \<in> {s..t} \<Longrightarrow> r \<le> b u"
    and roof: "\<And>u. u \<in> {s..t} \<Longrightarrow> L (a u) (b u) \<le> C"
  shows "b t \<le> b s + 1"
proof -
  have sign_checks: "ray_pos (pder pA) r 1" "ray_pos (psub (smul 4 pA) (pder pA)) r 1"
    "ray_pos (padd pA (smul 2 pB)) r 1" "ray_pos (psub pA (smul 2 pB)) r 1"
    "ray_pos (pmul pB (escape_N pA pB)) r 1"
    using signs by (simp_all add: inward_tail_ok_def)
  have tail: "0 < pev (pder pA) y" "pev (pder pA) y < 4 * pev pA y"
    "2 * \<bar>pev pB y\<bar> < pev pA y"
    "0 < pev pB y * N y"
    if y: "r \<le> y" for y
  proof -
    from ray_pos_on_right[OF sign_checks(1) y] show "0 < pev (pder pA) y" .
    from ray_pos_on_right[OF sign_checks(2) y] show "pev (pder pA) y < 4 * pev pA y"
      by (simp add: psub_def)
    have "0 < pev pA y + 2 * pev pB y" and "0 < pev pA y - 2 * pev pB y"
      using ray_pos_on_right[OF sign_checks(3) y] ray_pos_on_right[OF sign_checks(4) y]
      by (simp_all add: psub_def)
    then show "2 * \<bar>pev pB y\<bar> < pev pA y" by (simp add: abs_if)
    show "0 < pev pB y * N y"
      using ray_pos_on_right[OF sign_checks(5) y] by (simp add: N_def psub_def mult_ac)
  qed
  let ?k = "\<lambda>y. 4 * pev pA (max r y) / pev (pder pA) (max r y)"
  let ?H = "\<lambda>y. LBINT x=r..y. ?k x"
  have kcont: "continuous_on S ?k" for S
  proof (rule continuous_at_imp_continuous_on, intro ballI)
    fix y assume "y \<in> S"
    have m: "isCont (\<lambda>x. max r x) y" by (intro continuous_intros)
    have a: "isCont (\<lambda>x. pev pA (max r x)) y"
      by (rule isCont_o2[OF m DERIV_isCont[OF pev_pder]])
    have d: "isCont (\<lambda>x. pev (pder pA) (max r x)) y"
      by (rule isCont_o2[OF m DERIV_isCont[OF pev_pder]])
    have nz: "pev (pder pA) (max r y) \<noteq> 0" using tail(1)[of "max r y"] by simp
    show "isCont ?k y" by (intro continuous_intros a d nz)
  qed
  have H: "(?H has_real_derivative ?k y) (at y)" for y
  proof -
    let ?l = "min r y - 1"
    let ?u = "max r y + 1"
    have cont: "continuous_on {?l..?u} ?k" by (rule kcont)
    have bounds: "?l < r" "r < ?u" "?l < y" "y < ?u"
      by (simp_all add: min_def max_def split: if_splits)
    have "y \<in> interior {?l..?u}" using bounds by simp
    then have at: "at y within {?l..?u} = at y" by (rule at_within_interior)
    have le: "?l \<le> r" "r \<le> ?u" "?l \<le> y" "y \<le> ?u"
      using bounds by (simp_all add: less_imp_le)
    have "(?H has_vector_derivative ?k y) (at y within {?l..?u})"
      by (rule interval_integral_FTC2[OF le(1,2) cont le(3,4)])
    then show ?thesis by (simp add: at has_real_derivative_iff_has_vector_derivative)
  qed
  have grow: "b t - b s \<le> ?H (b t) - ?H (b s)" if bt: "b s \<le> b t"
  proof -
    have "0 \<le> (?H (b t) - b t) - (?H (b s) - b s)"
    proof -
      have "?H (b s) - b s \<le> ?H (b t) - b t"
      proof (rule DERIV_nonneg_imp_nondecreasing[OF bt])
        fix y assume yr: "b s \<le> y" "y \<le> b t"
        have ry: "r \<le> y" using ray[of s] st yr(1) by auto
        have "1 \<le> ?k y" using tail(1,2)[OF ry] ry by (simp add: le_divide_eq)
        moreover have "((\<lambda>u. ?H u - u) has_real_derivative (?k y - 1)) (at y)"
          using DERIV_diff[OF H DERIV_ident, of y] by simp
        ultimately show "\<exists>d. ((\<lambda>u. ?H u - u) has_real_derivative d) (at y) \<and> 0 \<le> d"
          by (intro exI[of _ "?k y-1"]) simp
      qed
      then show ?thesis by simp
    qed
    then show ?thesis by linarith
  qed
  have dec: "?H (b t) - (a t)^2 \<le> ?H (b s) - (a s)^2"
  proof (rule DERIV_nonpos_imp_nonincreasing[OF st])
    fix u assume u: "s \<le> u" "u \<le> t"
    have ui: "u \<in> {s..t}" using u by simp
    have R: "r \<le> b u" by (rule ray[OF ui])
    let ?A = "pev pA (b u)"
    let ?B = "pev pB (b u)"
    let ?D = "pev (pder pA) (b u)"
    let ?E = "pev (pder pB) (b u)"
    let ?v = "a u"
    have da: "(a has_real_derivative 2 * ?B - 2 * ?v * ?A) (at u)"
      and db: "(b has_real_derivative 2 * ?v * ?E - ?v^2 * ?D) (at u)"
      using run ui by (auto simp: orbit_on_def)
    have Had: "((\<lambda>w. ?H (b w)) has_real_derivative
      (4 * ?A / ?D * (2 * ?v * ?E - ?v^2 * ?D))) (at u)"
      using DERIV_chain2[OF H db] R by simp
    have ad: "((\<lambda>w. (a w)^2) has_real_derivative (2 * ?v * (2 * ?B - 2 * ?v * ?A))) (at u)"
      using DERIV_power[OF da, of 2] by (simp add: mult_ac)
    have field: "4 * ?A / ?D * (2 * ?v * ?E - ?v^2 * ?D) - 2 * ?v * (2 * ?B - 2 * ?v * ?A)
        = -4 * (?v * N (b u)) / ?D"
      using tail(1)[OF R] by (simp add: N_def field_simps algebra_simps power2_eq_square)
    have daB: "0 \<le> ?v * ?B"
    proof -
      have "0 \<le> ?v^2 * ?A" using tail(3)[OF R] by simp
      then show ?thesis using roof[OF ui] unfolding L_def by linarith
    qed
    have "0 \<le> ?v * N (b u)"
      using tail(4)[OF R] daB by (auto simp: zero_less_mult_iff zero_le_mult_iff)
    then have "-4 * (?v * N (b u)) / ?D \<le> 0"
      using tail(1)[OF R] by (simp add: divide_le_0_iff)
    moreover have "((\<lambda>w. ?H (b w) - (a w)^2) has_real_derivative
        (-4 * (?v * N (b u)) / ?D)) (at u)"
      using DERIV_diff[OF Had ad] field by simp
    ultimately show "\<exists>d. ((\<lambda>w. ?H (b w) - (a w)^2) has_real_derivative d) (at u) \<and> d \<le> 0"
      by blast
  qed
  have T: "t \<in> {s..t}" using st by simp
  have Ap: "0 < pev pA (b t)" using tail(3)[OF ray[OF T]] by simp
  have small: "2 * \<bar>pev pB (b t)\<bar> / pev pA (b t) \<le> 1"
    using Ap less_imp_le[OF tail(3)[OF ray[OF T]]] by simp
  have "\<bar>a t\<bar> \<le> 1" using amplitude_below_roof[OF Ap roof[OF T]] small by linarith
  then have sq: "(a t)^2 \<le> 1" using abs_le_square_iff[of "a t" "1::real"] by simp
  show ?thesis
  proof (cases "b s \<le> b t")
    case True
    have "0 \<le> (a s)^2" by simp
    with grow[OF True] dec sq show ?thesis by linarith
  next
    case False
    then show ?thesis by simp
  qed
qed

theorem checked_inward_tail:
  assumes ok: "inward_tail_ok pA pB r"
    and orbit: "orbit_on {0..T} a b" and time: "0 \<le> T"
    and roof: "\<And>u. u \<in> {0..T} \<Longrightarrow> L (a u) (b u) \<le> C"
    and start: "b 0 \<le> r"
  shows "b T \<le> r + 1"
proof (cases "r \<le> b T")
  case False
  then show ?thesis by simp
next
  case True
  let ?g = "\<lambda>u. - b (T-u)"
  have cont: "isCont ?g u" if u: "0 \<le> u" "u \<le> T" for u
  proof -
    have "T-u \<in> {0..T}" using u by simp
    then have outer: "isCont b (T-u)" using orbit by (auto simp: orbit_on_def intro: DERIV_isCont)
    have inner: "isCont (\<lambda>v. T-v) u" by (intro continuous_intros)
    show ?thesis by (rule isCont_minus[OF isCont_o2[OF inner outer]])
  qed
  have g0: "?g 0 \<le> -r" using True by simp
  have gt: "-r \<le> ?g T" using start by simp
  from first_hit[OF cont time g0 gt] obtain u where u:
    "0 \<le> u" "u \<le> T" "?g u = -r" "\<forall>v. 0 \<le> v \<and> v \<le> u \<longrightarrow> ?g v \<le> -r"
    by blast
  let ?s = "T-u"
  have st: "?s \<le> T" using u by simp
  have b0: "b ?s = r" using u by simp
  have within: "{?s..T} \<subseteq> {0..T}" using u by auto
  have suffix: "orbit_on {?s..T} a b" using orbit within unfolding orbit_on_def by blast
  have ray: "r \<le> b v" if v: "v \<in> {?s..T}" for v
  proof -
    have "0 \<le> T-v \<and> T-v \<le> u" using v by auto
    then have "?g (T-v) \<le> -r" using u(4) by blast
    then show ?thesis by simp
  qed
  have suffix_roof: "L (a v) (b v) \<le> C" if "v \<in> {?s..T}" for v
    by (rule roof[OF subsetD[OF within that]])
  have "b T \<le> b ?s + 1" by (rule inward_tail_excursion[OF ok suffix st ray suffix_roof])
  with b0 show ?thesis by simp
qed

end

lemma pev_b_reflection_derivative:
  "pev (pder (pcomp p [0,-1])) x = - pev (pder p) (-x)"
proof -
  have inner: "((\<lambda>y::real. -y) has_real_derivative -1) (at x)"
    using DERIV_minus[OF DERIV_ident, of x] by simp
  have reflection: "pev (pcomp p [0,-1]) = (\<lambda>y. pev p (-y))"
    by (rule ext) simp
  have d: "(pev (pcomp p [0,-1]) has_real_derivative - pev (pder p) (-x)) (at x)"
    unfolding reflection using DERIV_chain2[OF pev_pder[of p "-x"] inner] by simp
  show ?thesis by (rule DERIV_unique[OF pev_pder[of "pcomp p [0,-1]" x] d])
qed

context model
begin

theorem checked_inward_left_tail:
  assumes ok: "inward_tail_ok (pcomp pA [0,-1]) (pcomp pB [0,-1]) r"
    and orbit: "orbit_on {0..T} a b" and time: "0 \<le> T"
    and roof: "\<And>u. u \<in> {0..T} \<Longrightarrow> L (a u) (b u) \<le> C"
    and start: "-r \<le> b 0"
  shows "-r-1 \<le> b T"
proof -
  interpret F: model "pcomp pA [0,-1]" "pcomp pB [0,-1]" C by unfold_locales
  let ?x = "\<lambda>u. - b u"
  have refl: "F.orbit_on {0..T} a ?x"
    unfolding F.orbit_on_def
  proof (intro ballI conjI)
    fix u assume u: "u \<in> {0..T}"
    from orbit u show "(a has_real_derivative
      2 * pev (pcomp pB [0,-1]) (?x u) -
      2 * a u * pev (pcomp pA [0,-1]) (?x u)) (at u)"
      unfolding orbit_on_def by simp
    from orbit u have d: "(b has_real_derivative
      2 * a u * pev (pder pB) (b u) - (a u)^2 * pev (pder pA) (b u)) (at u)"
      unfolding orbit_on_def by blast
    show "(?x has_real_derivative
      2 * a u * pev (pder (pcomp pB [0,-1])) (?x u) -
      (a u)^2 * pev (pder (pcomp pA [0,-1])) (?x u)) (at u)"
      using DERIV_minus[OF d] by (simp add: pev_b_reflection_derivative algebra_simps)
  qed
  have roof': "F.L (a u) (?x u) \<le> C" if "u \<in> {0..T}" for u
    using roof[OF that] by (simp add: F.L_def L_def)
  have "?x 0 \<le> r" using start by simp
  from F.checked_inward_tail[OF ok refl time roof' this] show ?thesis by simp
qed

end

end
