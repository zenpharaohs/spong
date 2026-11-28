theory Residual_Check
  imports Residual
begin

section \<open>Polynomial witnesses for a contracting b-chart\<close>

text \<open>
  The center line is supplied as exact power coefficients. A Chebyshev fit
  may propose the line and the slice endpoints. The executable checker
  derives the defect, the oriented travel polynomial and its secant bound
  directly from the loss coefficients, and checks every slice using exact
  Bernstein signs and the integral of the squared defect.
\<close>

fun residual_integral_aux :: "nat \<Rightarrow> real list \<Rightarrow> real list" where
  "residual_integral_aux n [] = []"
| "residual_integral_aux n (c # cs) = c / real n # residual_integral_aux (Suc n) cs"

definition residual_integral :: "real list \<Rightarrow> real list" where
  "residual_integral p = 0 # residual_integral_aux 1 p"

lemma integrand_aux:
  assumes "n > 0"
  shows "real n * pev (residual_integral_aux n p) x + x * pev (pder (residual_integral_aux n p)) x = pev p x"
  using assms
proof (induction p arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  have n: "real n \<noteq> 0" using Cons.prems by simp
  have eq: "real (Suc n) * pev (residual_integral_aux (Suc n) cs) x +
      x * pev (pder (residual_integral_aux (Suc n) cs)) x = pev cs x"
    by (rule Cons.IH) simp
  show ?case using arg_cong[OF eq, of "\<lambda>y. x*y"] n
    by (simp add: algebra_simps)
qed

lemma residual_integral_derivative:
  "(pev (residual_integral p) has_real_derivative pev p x) (at x)"
  using pev_pder[of "residual_integral p" x] integrand_aux[of 1 p x]
  by (simp add: residual_integral_def)

datatype residual_slice = RSlice
  (rleft: real) (rright: real) (rradius: real) (rerror: real)
  (rtlo: real) (rthi: real) (rtlin: real) (rqlo: real) (rqhi: real)
  (rhhi: real) (rhlin: real)

definition residual_lower :: "residual_slice \<Rightarrow> real" where
  "residual_lower S = rtlo S - rtlin S * rradius S + min 0 (rqlo S) * rradius S ^ 2"

definition residual_upper :: "residual_slice \<Rightarrow> real" where
  "residual_upper S = rthi S + rtlin S * rradius S + max 0 (rqhi S) * rradius S ^ 2"

definition residual_lambda :: "residual_slice \<Rightarrow> real" where
  "residual_lambda S = - (rhhi S + rhlin S * rradius S) / residual_upper S ^ 2"

definition residual_weight :: "residual_slice \<Rightarrow> real" where
  "residual_weight S = (17/16) / (residual_lambda S * residual_lower S ^ 2)"

definition residual_bounds :: "real list \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "residual_bounds p l u a b = (pos_on 0 (psub p [a]) l u \<and> pos_on 0 (psub [b] p) l u)"

lemma residual_bounds_sound:
  assumes "residual_bounds p l u a b" "l \<le> s" "s \<le> u"
  shows "a < pev p s" "pev p s < b"
proof -
  from assms(1) have "pos_on 0 (psub p [a]) l u" "pos_on 0 (psub [b] p) l u"
    by (simp_all add: residual_bounds_def)
  from pos_on_sound[OF this(1) assms(2,3)] pos_on_sound[OF this(2) assms(2,3)]
  show "a < pev p s" "pev p s < b" by simp_all
qed

fun residual_chain_check ::
  "(real \<Rightarrow> residual_slice \<Rightarrow> bool) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> residual_slice list \<Rightarrow> bool" where
  "residual_chain_check check l e0 e1 [] = (l = 1 \<and> e0 \<le> e1)"
| "residual_chain_check check l e0 e1 (S # Ss) =
    (l = rleft S \<and> check e0 S \<and> residual_chain_check check (rright S) (rerror S) e1 Ss)"

lemma residual_secant:
  fixes T T0 T1 T2 V0 V1 e q :: real
  assumes nz: "T \<noteq> 0" "T0 \<noteq> 0"
    and T: "T = T0+T1*e+T2*e^2"
  shows "((V1*T0-V0*T1-V0*T2*e)/(T0*T)*e - (q*T0-V0)/T0)*T =
    V0+V1*e-q*T"
proof -
  have "((V1*T0-V0*T1-V0*T2*e)/(T0*T)*e - (q*T0-V0)/T0)*T =
      ((V1*T0-V0*T1-V0*T2*e)*e - (q*T0-V0)*T)/T0"
    using nz by (simp add: field_simps)
  also have "\<dots> = V0+V1*e-q*T"
    using nz(2) unfolding T by (simp add: field_simps power2_eq_square algebra_simps)
  finally show ?thesis .
qed

definition chart_A_poly where
  "chart_A_poly pA b0 w = pcomp pA [b0,w]"
definition chart_B_poly where
  "chart_B_poly pB b0 w = pcomp pB [b0,w]"
definition chart_dA_poly where
  "chart_dA_poly pA b0 w = smul (sgn w) (pcomp (pder pA) [b0,w])"
definition chart_dB_poly where
  "chart_dB_poly pB b0 w = smul (sgn w) (pcomp (pder pB) [b0,w])"

definition res_T2_poly where
  "res_T2_poly pA b0 w = smul (-1) (chart_dA_poly pA b0 w)"
definition res_T1_poly where
  "res_T1_poly pA pB b0 w p = smul 2 (psub (chart_dB_poly pB b0 w) (pmul p (chart_dA_poly pA b0 w)))"
definition res_T0_poly where
  "res_T0_poly pA pB b0 w p = pmul p (psub (smul 2 (chart_dB_poly pB b0 w)) (pmul p (chart_dA_poly pA b0 w)))"

definition res_V1_poly where
  "res_V1_poly pA b0 w = smul (-2*abs w) (chart_A_poly pA b0 w)"
definition res_V0_poly where
  "res_V0_poly pA pB b0 w p = smul (2*abs w) (psub (chart_B_poly pB b0 w) (pmul p (chart_A_poly pA b0 w)))"

definition res_H0_poly where
  "res_H0_poly pA pB b0 w p = psub (pmul (res_V1_poly pA b0 w) (res_T0_poly pA pB b0 w p)) (pmul (res_V0_poly pA pB b0 w p) (res_T1_poly pA pB b0 w p))"
definition res_H1_poly where
  "res_H1_poly pA pB b0 w p = smul (-1) (pmul (res_V0_poly pA pB b0 w p) (res_T2_poly pA b0 w))"
definition res_defect_poly where
  "res_defect_poly pA pB b0 w p = psub (pmul (pder p) (res_T0_poly pA pB b0 w p)) (res_V0_poly pA pB b0 w p)"
definition res_energy_poly where
  "res_energy_poly pA pB b0 w p = residual_integral (pmul (res_defect_poly pA pB b0 w p) (res_defect_poly pA pB b0 w p))"

definition check_residual_slice_with where
  "check_residual_slice_with t0 t1 t2 h0 h1 energy e0 S =
    (let l=rleft S; u=rright S; r=rradius S; L=residual_lower S; U=residual_upper S;
        k=residual_lambda S; K=residual_weight S; E=pev energy u-pev energy l
     in l < u \<and> 0 < e0 \<and> 0 < r \<and> 0 < rerror S \<and> 0 < L \<and> 0 < U \<and> 0 < k \<and>
        residual_bounds t0 l u (rtlo S) (rthi S) \<and>
        residual_bounds t1 l u (- rtlin S) (rtlin S) \<and>
        residual_bounds t2 l u (rqlo S) (rqhi S) \<and>
        pos_on 0 (psub [rhhi S] h0) l u \<and>
        residual_bounds h1 l u (- rhlin S) (rhlin S) \<and>
        e0^2 + K*E < r^2 \<and>
        e0^2 * inverse ((1+k*(u-l)/8)^8) + K*E \<le> rerror S ^ 2)"

definition check_residual_slice where
  "check_residual_slice pA pB b0 w p =
     check_residual_slice_with (res_T0_poly pA pB b0 w p)
       (res_T1_poly pA pB b0 w p)
       (res_T2_poly pA b0 w)
       (res_H0_poly pA pB b0 w p)
       (res_H1_poly pA pB b0 w p)
       (res_energy_poly pA pB b0 w p)"

definition check_residual_patch where
  "check_residual_patch pA pB b0 w p =
     residual_chain_check
      (check_residual_slice_with (res_T0_poly pA pB b0 w p)
       (res_T1_poly pA pB b0 w p)
       (res_T2_poly pA b0 w)
       (res_H0_poly pA pB b0 w p)
       (res_H1_poly pA pB b0 w p)
       (res_energy_poly pA pB b0 w p))"

locale b_residual = model pA pB C for pA pB C +
  fixes b0 w :: real and p :: "real list"
  assumes bw: "w \<noteq> 0"
begin

abbreviation "b_at s \<equiv> b0+w*s"
abbreviation "orientation \<equiv> sgn w"

abbreviation "res_T2 \<equiv> Residual_Check.res_T2_poly pA b0 w"
abbreviation "res_T1 \<equiv> Residual_Check.res_T1_poly pA pB b0 w p"
abbreviation "res_T0 \<equiv> Residual_Check.res_T0_poly pA pB b0 w p"
abbreviation "res_V1 \<equiv> Residual_Check.res_V1_poly pA b0 w"
abbreviation "res_V0 \<equiv> Residual_Check.res_V0_poly pA pB b0 w p"
abbreviation "res_H0 \<equiv> Residual_Check.res_H0_poly pA pB b0 w p"
abbreviation "res_H1 \<equiv> Residual_Check.res_H1_poly pA pB b0 w p"
abbreviation "res_defect \<equiv> Residual_Check.res_defect_poly pA pB b0 w p"
abbreviation "res_energy \<equiv> Residual_Check.res_energy_poly pA pB b0 w p"
abbreviation "residual_slice_ok \<equiv> Residual_Check.check_residual_slice pA pB b0 w p"

lemma res_energy_derivative:
  "(pev res_energy has_real_derivative (pev res_defect s)^2) (at s)"
  using residual_integral_derivative[of "pmul res_defect res_defect" s]
  by (simp add: res_energy_poly_def power2_eq_square)

lemma travel_expansion:
  "orientation * Fb (pev p s+e) (b_at s) = pev res_T0 s + pev res_T1 s*e + pev res_T2 s*e^2"
  by (simp add: Fb_def res_T0_poly_def res_T1_poly_def res_T2_poly_def chart_dA_poly_def chart_dB_poly_def power2_eq_square algebra_simps)

lemma normal_expansion:
  "abs w * Fa (pev p s+e) (b_at s) = pev res_V0 s + pev res_V1 s*e"
  by (simp add: Fa_def res_V0_poly_def res_V1_poly_def chart_A_poly_def chart_B_poly_def algebra_simps)

lemma residual_point_bounds:
  assumes ok: "residual_slice_ok e0 S" and s: "rleft S \<le> s" "s \<le> rright S"
    and e: "\<bar>e\<bar> \<le> rradius S"
  defines "T \<equiv> orientation * Fb (pev p s+e) (b_at s)"
  shows "residual_lower S \<le> T" "T \<le> residual_upper S"
     "residual_lower S \<le> pev res_T0 s" "pev res_T0 s \<le> residual_upper S"
     "pev res_H0 s + pev res_H1 s*e \<le> rhhi S + rhlin S*rradius S"
proof -
  from ok have checks:
    "residual_bounds res_T0 (rleft S) (rright S) (rtlo S) (rthi S)"
    "residual_bounds res_T1 (rleft S) (rright S) (-rtlin S) (rtlin S)"
    "residual_bounds res_T2 (rleft S) (rright S) (rqlo S) (rqhi S)"
    "pos_on 0 (psub [rhhi S] res_H0) (rleft S) (rright S)"
    "residual_bounds res_H1 (rleft S) (rright S) (-rhlin S) (rhlin S)"
    and r: "0 < rradius S"
    by (simp_all add: check_residual_slice_def check_residual_slice_with_def Let_def)
  let ?r = "rradius S"
  have t0: "rtlo S \<le> pev res_T0 s" "pev res_T0 s \<le> rthi S"
    using residual_bounds_sound[OF checks(1) s] by linarith+
  have m1: "\<bar>pev res_T1 s\<bar> \<le> rtlin S"
    using residual_bounds_sound[OF checks(2) s] by linarith
  have h1: "\<bar>pev res_H1 s\<bar> \<le> rhlin S"
    using residual_bounds_sound[OF checks(5) s] by linarith
  have nonnegative: "0 \<le> rtlin S" "0 \<le> rhlin S"
    using m1 h1 by linarith+
  have sq: "e^2 \<le> ?r^2" using e r by (simp add: power2_le_iff_abs_le)
  have t1: "-rtlin S*?r \<le> pev res_T1 s*e" "pev res_T1 s*e \<le> rtlin S*?r"
  proof -
    have "\<bar>pev res_T1 s*e\<bar> \<le> rtlin S*?r"
      unfolding abs_mult by (intro mult_mono[OF m1 e]) (use nonnegative in simp_all)
    then show "-rtlin S*?r \<le> pev res_T1 s*e" "pev res_T1 s*e \<le> rtlin S*?r"
      by linarith+
  qed
  have t2: "min 0 (rqlo S)*?r^2 \<le> pev res_T2 s*e^2"
      "pev res_T2 s*e^2 \<le> max 0 (rqhi S)*?r^2"
  proof -
    have "min 0 (rqlo S)*?r^2 \<le> min 0 (rqlo S)*e^2"
      by (rule mult_left_mono_neg[OF sq]) simp
    also have "\<dots> \<le> pev res_T2 s*e^2"
      by (intro mult_right_mono) (use residual_bounds_sound[OF checks(3) s] in auto)
    finally show "min 0 (rqlo S)*?r^2 \<le> pev res_T2 s*e^2" .
    have "pev res_T2 s*e^2 \<le> max 0 (rqhi S)*e^2"
      by (intro mult_right_mono) (use residual_bounds_sound[OF checks(3) s] in auto)
    also have "\<dots> \<le> max 0 (rqhi S)*?r^2" by (rule mult_left_mono[OF sq]) simp
    finally show "pev res_T2 s*e^2 \<le> max 0 (rqhi S)*?r^2" .
  qed
  show "residual_lower S \<le> T" "T \<le> residual_upper S"
    using t0 t1 t2 travel_expansion[of s e] unfolding T_def residual_lower_def residual_upper_def by linarith+
  have minus: "0 \<le> rtlin S*?r" using nonnegative r by simp
  have plus: "min 0 (rqlo S)*?r^2 \<le> 0" by (intro mult_nonpos_nonneg) simp_all
  from t0(1) minus plus show "residual_lower S \<le> pev res_T0 s"
    unfolding residual_lower_def by linarith
  have more: "0 \<le> max 0 (rqhi S)*?r^2" by simp
  from t0(2) minus more show "pev res_T0 s \<le> residual_upper S"
    unfolding residual_upper_def by linarith
  have "\<bar>pev res_H1 s*e\<bar> \<le> rhlin S*?r"
    unfolding abs_mult by (intro mult_mono[OF h1 e]) (use nonnegative in simp_all)
  moreover have "pev res_H0 s < rhhi S" using pos_on_sound[OF checks(4) s] by simp
  ultimately show "pev res_H0 s + pev res_H1 s*e \<le> rhhi S + rhlin S*?r" by linarith
qed

lemma residual_slice_reaches:
  assumes ok: "residual_slice_ok e0 S" and orb: "orbit_on {t0..} a b"
    and at0: "b t0 = b_at (rleft S)" "\<bar>a t0-pev p (rleft S)\<bar> \<le> e0"
  shows "\<exists>T\<ge>t0. b T = b_at (rright S) \<and> \<bar>a T-pev p (rright S)\<bar> \<le> rerror S"
proof -
  let ?s = "\<lambda>t. (b t-b0)/w"
  let ?e = "\<lambda>t. a t-pev p (?s t)"
  let ?v = "\<lambda>t. Fb (a t) (b t)/w"
  let ?de = "\<lambda>t. Fa (a t) (b t)-pev (pder p) (?s t)*?v t"
  let ?L = "residual_lower S"
  let ?U = "residual_upper S"
  let ?k = "residual_lambda S"
  let ?K = "residual_weight S"
  have aw: "0 < abs w" using bw by simp
  from ok have wide: "rleft S < rright S"
    and r: "0 < e0" "0 < rradius S" "0 < rerror S"
    and pos: "0 < ?L" "0 < ?U" "0 < ?k"
    and tube: "e0^2 + ?K*(pev res_energy (rright S)-pev res_energy (rleft S)) < rradius S^2"
    and ex: "e0^2 * inverse ((1+?k*(rright S-rleft S)/8)^8)
               + ?K*(pev res_energy (rright S)-pev res_energy (rleft S)) \<le> rerror S^2"
    by (simp_all add: check_residual_slice_def check_residual_slice_with_def Let_def)
  have start: "?s t0 = rleft S" "\<bar>?e t0\<bar> \<le> e0" using at0 bw by simp_all
  have K: "inverse (?k * ?L^2) < ?K"
  proof -
    have pos_inv: "0 < inverse (?k * ?L^2)" using pos by simp
    have "1 * inverse (?k * ?L^2) < (17/16) * inverse (?k * ?L^2)"
      by (rule mult_strict_right_mono[OF _ pos_inv]) simp
    then show ?thesis unfolding residual_weight_def divide_inverse by simp
  qed
  have dx: "(?s has_real_derivative ?v t) (at t)" and de: "(?e has_real_derivative ?de t) (at t)"
    if "t0 \<le> t" for t
  proof -
    have d1: "(a has_real_derivative Fa (a t) (b t)) (at t)"
      and d2: "(b has_real_derivative Fb (a t) (b t)) (at t)"
      using that orb by (simp_all add: orbit_on_def Fa_def Fb_def)
    show "(?s has_real_derivative ?v t) (at t)" using d2 bw by (auto intro!: derivative_eq_intros)
    from d1 pev_chain[OF this, of p] show "(?e has_real_derivative ?de t) (at t)"
      by (rule DERIV_diff)
  qed
  have coord: "b t = b_at (?s t)" for t using bw by simp
  have field: "?v t \<ge> ?L/abs w \<and> (\<exists>c f. c \<le> -?k \<and>
      f^2 \<le> (pev res_defect (?s t))^2 / ?L^2 \<and> ?de t = ?v t*(c*?e t+f))"
    if t: "t0 \<le> t" and idx: "rleft S \<le> ?s t" "?s t \<le> rright S"
       and rad: "\<bar>?e t\<bar> \<le> rradius S" for t
  proof -
    let ?travel = "orientation * Fb (a t) (b t)"
    let ?center_travel = "pev res_T0 (?s t)"
    let ?center_normal = "pev res_V0 (?s t)"
    let ?H = "pev res_H0 (?s t) + pev res_H1 (?s t)*?e t"
    let ?D = "pev res_defect (?s t)"
    let ?c = "?H / (?center_travel*?travel)"
    let ?f = "-?D / ?center_travel"
    have a: "pev p (?s t)+?e t = a t" by simp
    have lim: "?L \<le> ?travel" "?travel \<le> ?U" "?L \<le> ?center_travel" "?center_travel \<le> ?U"
      "?H \<le> rhhi S+rhlin S*rradius S"
      using residual_point_bounds[OF ok idx rad] by (simp_all only: a coord[symmetric])
    have pp: "0 < ?center_travel" "0 < ?travel" using lim pos by linarith+
    have v: "?v t = ?travel/abs w"
    proof (cases "w < 0")
      case True
      then show ?thesis by (simp add: sgn_if abs_if)
    next
      case False
      then have "0 < w" using bw by linarith
      then show ?thesis by (simp add: sgn_if abs_if)
    qed
    have speed: "?L/abs w \<le> ?v t" using divide_right_mono[OF lim(1) less_imp_le[OF aw]] v by simp
    have hu: "rhhi S+rhlin S*rradius S = -?k*?U^2"
      unfolding residual_lambda_def using pos by simp
    have "?center_travel*?travel \<le> ?U^2"
      unfolding power2_eq_square by (rule mult_mono) (use pp lim pos in auto)
    then have "?k*(?center_travel*?travel) \<le> ?k*?U^2"
      using pos by (intro mult_left_mono) auto
    with hu lim(5) have "?H \<le> -?k*(?center_travel*?travel)" by linarith
    then have cc: "?c \<le> -?k" using pp by (simp add: divide_le_eq)
    have dd: "?f^2 \<le> ?D^2 / ?L^2"
    proof -
      have "0 < ?L^2" using pos by simp
      moreover have "?L^2 \<le> ?center_travel^2"
        unfolding power2_eq_square by (rule mult_mono) (use lim pp pos in auto)
      ultimately have "?D^2 / ?center_travel^2 \<le> ?D^2 / ?L^2"
        by (intro divide_left_mono) (use pp in simp_all)
      then show ?thesis by (simp add: power_divide)
    qed
    have te: "?travel = ?center_travel + pev res_T1 (?s t)*?e t + pev res_T2 (?s t)*(?e t)^2"
      using travel_expansion[of "?s t" "?e t"] by (simp only: a coord[symmetric])
    have ne: "abs w * Fa (a t) (b t) = ?center_normal + pev res_V1 (?s t)*?e t"
      using normal_expansion[of "?s t" "?e t"] by (simp only: a coord[symmetric])
    have h: "?H = pev res_V1 (?s t)*?center_travel - ?center_normal*pev res_T1 (?s t)
        - ?center_normal*pev res_T2 (?s t)*?e t"
      by (simp add: res_H0_poly_def res_H1_poly_def algebra_simps)
    have d: "?D = pev (pder p) (?s t)*?center_travel - ?center_normal"
      by (simp add: res_defect_poly_def)
    have secant: "(?c*?e t-?D/?center_travel)*?travel =
      abs w * Fa (a t) (b t) - pev (pder p) (?s t)*?travel"
      unfolding h d ne
      by (rule residual_secant[OF less_imp_neq[OF pp(2), symmetric]
            less_imp_neq[OF pp(1), symmetric] te])
    have alg: "(?c*?e t+?f)*?travel = abs w * Fa (a t) (b t) - pev (pder p) (?s t)*?travel"
      using secant by (simp only: diff_conv_add_uminus minus_divide_left)
    have normal: "(abs w * Fa (a t) (b t))/abs w = Fa (a t) (b t)" using aw by simp
    have tangent: "(pev (pder p) (?s t)*?travel)/abs w = pev (pder p) (?s t)*?v t"
      unfolding v by (rule times_divide_eq_right[symmetric])
    have "?v t*(?c*?e t+?f) = ((?c*?e t+?f)*?travel)/abs w"
      by (simp only: v times_divide_eq_left mult.commute)
    also have "\<dots> = (abs w * Fa (a t) (b t) - pev (pder p) (?s t)*?travel)/abs w"
      by (rule arg_cong[OF alg])
    also have "\<dots> = (abs w * Fa (a t) (b t))/abs w - (pev (pder p) (?s t)*?travel)/abs w"
      by (rule diff_divide_distrib)
    also have "\<dots> = ?de t" by (simp only: normal tangent)
    finally have eq: "?de t = ?v t*(?c*?e t+?f)" by (rule sym)
    show ?thesis using speed cc dd eq by blast
  qed
  obtain T where T: "t0 \<le> T" "?s T = rright S" "\<bar>?e T\<bar> \<le> rerror S"
    using residual_frame_reaches[OF wide pos(3,1) divide_pos_pos[OF pos(1) aw] K
      r(1) less_imp_le[OF r(3)] r(2) start dx de res_energy_derivative field tube ex]
    by blast
  have bT: "b T = b_at (rright S)" using coord[of T] by (simp only: T(2))
  have aT: "\<bar>a T-pev p (rright S)\<bar> \<le> rerror S" using T(3) by (simp only: T(2))
  show ?thesis by (intro exI[of _ T] conjI T(1) bT aT)
qed

abbreviation "residual_chain_ok \<equiv> residual_chain_check residual_slice_ok"

lemma residual_chain_reaches:
  assumes ok: "residual_chain_ok l e0 e1 Ss" and orb: "orbit_on {t0..} a b"
    and start: "b t0 = b_at l" "\<bar>a t0-pev p l\<bar> \<le> e0"
  shows "\<exists>T\<ge>t0. b T = b_at 1 \<and> \<bar>a T-pev p 1\<bar> \<le> e1"
  using assms
proof (induction Ss arbitrary: l e0 t0)
  case Nil
  then show ?case by auto
next
  case (Cons S Ss)
  from Cons.prems(1) have l: "l = rleft S" and ok: "residual_slice_ok e0 S"
    and tail: "residual_chain_ok (rright S) (rerror S) e1 Ss" by simp_all
  obtain U where U: "t0 \<le> U" "b U = b_at (rright S)" "\<bar>a U-pev p (rright S)\<bar> \<le> rerror S"
    using residual_slice_reaches[OF ok Cons.prems(2) Cons.prems(3,4)[unfolded l]] by blast
  have run: "orbit_on {U..} a b" by (rule orbit_on_subset[OF Cons.prems(2)]) (use U(1) in auto)
  obtain T where T: "U \<le> T" "b T = b_at 1" "\<bar>a T-pev p 1\<bar> \<le> e1"
    using Cons.IH[OF tail run U(2,3)] by blast
  from order_trans[OF U(1) T(1)] T(2,3) show ?case by blast
qed

end

end
