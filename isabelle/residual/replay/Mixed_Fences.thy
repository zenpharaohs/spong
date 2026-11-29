theory Mixed_Fences
  imports Stable_Fences Spong_Uphill.Quartet_Launch
begin

datatype mx_chart = MX_A real | MX_B real | MX_Oblique real real real real

fun mx_x where
  "mx_x (MX_A d) (a,b) = d * a"
| "mx_x (MX_B d) (a,b) = d * b"
| "mx_x (MX_Oblique k d orig p) (a,b) = k * (a - orig) + d * (b - p)"

fun mx_y where
  "mx_y (MX_A d) (a,b) = b"
| "mx_y (MX_B d) (a,b) = a"
| "mx_y (MX_Oblique k d orig p) (a,b) = a - orig"

fun mx_dir where
  "mx_dir (MX_A d) = d"
| "mx_dir (MX_B d) = d"
| "mx_dir (MX_Oblique k d orig p) = d"

fun mx_point where
  "mx_point (MX_A d) x y = (d * x,y)"
| "mx_point (MX_B d) x y = (y,d * x)"
| "mx_point (MX_Oblique k d orig p) x y = (orig + y,p + d * (x - k * y))"

definition mx_chart_ok where "mx_chart_ok C = (mx_dir C = 1 \<or> mx_dir C = -1)"

lemma mx_inverse:
  assumes "mx_chart_ok C"
  shows "mx_point C (mx_x C z) (mx_y C z) = z"
    "mx_x C (mx_point C x y) = x" "mx_y C (mx_point C x y) = y"
  using assms by (cases z; cases C; auto simp: mx_chart_ok_def)+

lemma mx_point_affine:
  "mx_point C x ((1 - r) * l + r * u) = edge_point (mx_point C x l) (mx_point C x u) r"
  by (cases C; simp add: edge_point_def algebra_simps)

fun mx_ax where
  "mx_ax (MX_A d) = d" | "mx_ax (MX_B d) = 0" | "mx_ax (MX_Oblique k d orig p) = k"

fun mx_bx where
  "mx_bx (MX_A d) = 0" | "mx_bx (MX_B d) = d" | "mx_bx (MX_Oblique k d orig p) = d"

fun mx_ay where
  "mx_ay (MX_A d) = 0" | "mx_ay (MX_B d) = 1" | "mx_ay (MX_Oblique k d orig p) = 1"

fun mx_by where
  "mx_by (MX_A d) = 1" | "mx_by (MX_B d) = 0" | "mx_by (MX_Oblique k d orig p) = 0"

fun mx_arc where
  "mx_arc (MX_A d) u v = (smul d u,v)"
| "mx_arc (MX_B d) u v = (v,smul d u)"
| "mx_arc (MX_Oblique k d orig p) u v = (padd [orig] v, padd [p] (smul d (psub u (smul k v))))"

lemma mx_arc_value:
  "(pev (fst (mx_arc C u v)) s, pev (snd (mx_arc C u v)) s) = mx_point C (pev u s) (pev v s)"
  by (cases C) simp_all

definition mx_form where
  "mx_form A B i j u v = padd (smul i (fa_p A B u v)) (smul j (fb_p A B u v))"

definition mx_rate where
  "mx_rate A B C u v = mx_form A B (mx_ax C) (mx_bx C) u v"

definition mx_side where
  "mx_side A B C x h p =
    (let (u,v) = mx_arc C [x,h] p in
     psub (smul h (mx_form A B (mx_ay C) (mx_by C) u v))
          (pmul (pder p) (mx_rate A B C u v)))"

definition mx_box_ok where
  "mx_box_ok A B C l u b q =
    (let P = mx_rate A B C [l] [b,q - b];
         Q = mx_rate A B C [u] [b,q - b];
         M = mx_rate A B C [(l + u) / 2] [b,q - b]
     in b \<le> q \<and> pos01 8 P \<and> pos01 8 Q \<and>
        pos01 8 (psub (smul 2 M) (smul (1 / 2) (padd P Q))))"

definition mx_pad where "mx_pad p = take 3 (p@[0,0,0])"

lemma mx_pad_eq: "length p \<le> 3 \<Longrightarrow> pev (mx_pad p) s = pev p s"
  by (cases p; cases "drop 1 p"; cases "drop 2 p"; cases "drop 3 p"; auto simp: mx_pad_def)

definition mx_bounds where
  "mx_bounds u v = (let cs = quadratic_controls (mx_pad u) @ quadratic_controls (mx_pad v)
    in (Min (set cs), Max (set cs)))"

lemma mx_range:
  assumes len: "length u \<le> 3" "length v \<le> 3" and s: "0 \<le> s" "s \<le> 1"
  shows "fst (mx_bounds u v) \<le> pev u s" "pev u s \<le> snd (mx_bounds u v)"
    "fst (mx_bounds u v) \<le> pev v s" "pev v s \<le> snd (mx_bounds u v)"
proof -
  have pad: "length (mx_pad p) = 3" for p by (simp add: mx_pad_def)
  have cr: "control_range (mx_pad u) (fst (mx_bounds u v)) (snd (mx_bounds u v))"
    "control_range (mx_pad v) (fst (mx_bounds u v)) (snd (mx_bounds u v))"
    unfolding control_range_def mx_bounds_def Let_def list_all_iff
    using pad by (auto intro: Min_le Max_ge)
  show "fst (mx_bounds u v) \<le> pev u s" "pev u s \<le> snd (mx_bounds u v)"
    "fst (mx_bounds u v) \<le> pev v s" "pev v s \<le> snd (mx_bounds u v)"
    using control_range_sound[OF cr(1) s] control_range_sound[OF cr(2) s] mx_pad_eq[OF len(1)] mx_pad_eq[OF len(2)]
    by simp_all
qed

definition mx_leaf where
  "mx_leaf A B C x h lo hi =
    (let (a,b) = mx_arc C [x,h] lo; (c,d) = mx_arc C [x,h] hi;
         (l,u) = mx_bounds a c; (s,t) = mx_bounds b d
     in length a \<le> 3 \<and> length b \<le> 3 \<and> length c \<le> 3 \<and> length d \<le> 3
        \<and> mx_box_ok A B C l u s t)"

datatype mx_cover = MX_Box | MX_X mx_cover mx_cover | MX_Y mx_cover mx_cover

fun mx_travel_ok where
  "mx_travel_ok A B C x h l u MX_Box = mx_leaf A B C x h l u"
| "mx_travel_ok A B C x h l u (MX_X L R) =
    (mx_travel_ok A B C x (h / 2) (pcomp l [0,1 / 2]) (pcomp u [0,1 / 2]) L \<and>
     mx_travel_ok A B C (x + h / 2) (h / 2) (pcomp l [1 / 2,1 / 2]) (pcomp u [1 / 2,1 / 2]) R)"
| "mx_travel_ok A B C x h l u (MX_Y L R) =
    (let m = smul (1 / 2) (padd l u) in
     mx_travel_ok A B C x h l m L \<and> mx_travel_ok A B C x h m u R)"

lemma mx_lerp_bounds:
  fixes r x y l u :: real
  assumes r: "0 \<le> r" "r \<le> 1" and bounds: "l \<le> x" "l \<le> y" "x \<le> u" "y \<le> u"
  shows "l \<le> (1 - r) * x + r * y" "(1 - r) * x + r * y \<le> u"
proof -
  have nr: "0 \<le> 1 - r" using r by simp
  show "l \<le> (1 - r) * x + r * y"
    using add_mono[OF mult_left_mono[OF bounds(1) nr] mult_left_mono[OF bounds(2) r(1)]]
    by (simp add: algebra_simps)
  show "(1 - r) * x + r * y \<le> u"
    using add_mono[OF mult_left_mono[OF bounds(3) nr] mult_left_mono[OF bounds(4) r(1)]]
    by (simp add: algebra_simps)
qed

lemma mx_lerp_ex:
  fixes l y u :: real
  assumes "l \<le> y" "y \<le> u"
  obtains r where "0 \<le> r" "r \<le> 1" "y = (1 - r) * l + r * u"
proof -
  have "y \<in> closed_segment l u"
    unfolding closed_segment_eq_real_ivl1[OF order_trans[OF assms]] using assms by simp
  then obtain r where "0 \<le> r" "r \<le> 1" "y = (1 - r) * l + r * u" by (auto simp: in_segment)
  then show thesis by (rule that)
qed

context model
begin

abbreviation "mx_Fx M z \<equiv> mx_ax M * Fa (fst z) (snd z) + mx_bx M * Fb (fst z) (snd z)"
abbreviation "mx_Fy M z \<equiv> mx_ay M * Fa (fst z) (snd z) + mx_by M * Fb (fst z) (snd z)"

lemma mx_box_sound:
  assumes ok: "mx_box_ok pA pB M l u b q" and z: "l \<le> a" "a \<le> u" "b \<le> v" "v \<le> q"
  shows "0 < mx_Fx M (a,v)"
proof -
  have s: "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> v = b + (q - b) * s"
  proof (cases "b = q")
    case True with z show ?thesis by (intro exI[of _ 0]) auto
  next
    case False with z have d: "0 < q - b" by simp
    show ?thesis by (intro exI[of _ "(v - b) / (q - b)"]; use d z in \<open>simp add: divide_le_eq\<close>)
  qed
  then obtain s where s: "0 \<le> s" "s \<le> 1" "v = b + (q - b) * s" by auto
  let ?F = "\<lambda>a. mx_Fx M (a,v)"
  let ?P = "mx_rate pA pB M [l] [b,q - b]"
  let ?Q = "mx_rate pA pB M [u] [b,q - b]"
  let ?R = "mx_rate pA pB M [(l + u) / 2] [b,q - b]"
  from ok have ck: "pos01 8 ?P" "pos01 8 ?Q"
    "pos01 8 (psub (smul 2 ?R) (smul (1 / 2) (padd ?P ?Q)))"
    by (simp_all add: mx_box_ok_def Let_def)
  have b': "b + s * (q - b) = v" using s(3) by (simp add: mult.commute)
  from pos01_sound[OF ck(1) s(1,2)] pos01_sound[OF ck(2) s(1,2)]
    pos01_sound[OF ck(3) s(1,2)]
  have pos: "0 < ?F l" "0 < ?F u" "0 < 2 * ?F ((l + u) / 2) - (?F l + ?F u) / 2"
    by (simp_all add: mx_rate_def mx_form_def b')
  show ?thesis
  proof (cases "l = u")
    case True with z pos show ?thesis by simp
  next
    case False with z have d: "0 < u - l" by simp
    obtain t where t: "0 \<le> t" "t \<le> 1" and a: "a = (1 - t) * l + t * u"
      by (rule mx_lerp_ex[OF z(1,2)])
    have sum: "?F ((1 - t) * l + t * u) = (1 - t)^2 * ?F l +
      2 * t * (1 - t) * (2 * ?F ((l + u) / 2) - (?F l + ?F u) / 2) + t^2 * ?F u"
      by (simp add: Fa_def Fb_def power2_eq_square field_simps algebra_simps)
    have nm: "0 \<le> 2 * t * (1 - t)" using t by simp
    have mid: "0 \<le> 2 * t * (1 - t) * (2 * ?F ((l + u) / 2) - (?F l + ?F u) / 2)"
      by (intro mult_nonneg_nonneg nm less_imp_le[OF pos(3)])
    have ends: "0 < (1 - t)^2 * ?F l + t^2 * ?F u"
    proof (cases "t = 0")
      case True with pos show ?thesis by simp
    next
      case False then have "0 < t^2 * ?F u" using pos(2) by simp
      moreover have "0 \<le> (1 - t)^2 * ?F l" using pos(1) by simp
      ultimately show ?thesis by linarith
    qed
    show ?thesis using ends mid by (simp only: a sum; linarith)
  qed
qed

lemma mx_leaf_sound:
  assumes leaf: "mx_leaf pA pB M x h lo hi"
    and s: "0 \<le> s" "s \<le> 1" and y: "pev lo s \<le> y" "y \<le> pev hi s"
  shows "0 < mx_Fx M (mx_point M (x + h * s) y)"
proof -
  let ?L = "mx_arc M [x,h] lo" let ?U = "mx_arc M [x,h] hi"
  let ?a = "mx_bounds (fst ?L) (fst ?U)" let ?b = "mx_bounds (snd ?L) (snd ?U)"
  let ?p = "mx_point M (x + h * s) y"
  from leaf have len: "length (fst ?L) \<le> 3" "length (fst ?U) \<le> 3"
    "length (snd ?L) \<le> 3" "length (snd ?U) \<le> 3"
    and ok: "mx_box_ok pA pB M (fst ?a) (snd ?a) (fst ?b) (snd ?b)"
    by (simp_all add: mx_leaf_def split_def Let_def)
  obtain r where r: "0 \<le> r" "r \<le> 1" "y = (1 - r) * pev lo s + r * pev hi s"
    by (rule mx_lerp_ex[OF y])
  have arc: "mx_point M (x + h * s) (pev lo s) = (pev (fst ?L) s,pev (snd ?L) s)"
      "mx_point M (x + h * s) (pev hi s) = (pev (fst ?U) s,pev (snd ?U) s)"
    using mx_arc_value[of M "[x,h]" lo s] mx_arc_value[of M "[x,h]" hi s] by (simp_all add: mult.commute)
  have point: "?p = edge_point (mx_point M (x + h * s) (pev lo s))
      (mx_point M (x + h * s) (pev hi s)) r"
    unfolding r(3) by (rule mx_point_affine)
  have a: "fst ?a \<le> fst ?p" "fst ?p \<le> snd ?a"
    and b: "fst ?b \<le> snd ?p" "snd ?p \<le> snd ?b"
    using mx_lerp_bounds[OF r(1,2) mx_range(1)[OF len(1,2) s] mx_range(3)[OF len(1,2) s]
      mx_range(2)[OF len(1,2) s] mx_range(4)[OF len(1,2) s]]
      mx_lerp_bounds[OF r(1,2) mx_range(1)[OF len(3,4) s] mx_range(3)[OF len(3,4) s]
      mx_range(2)[OF len(3,4) s] mx_range(4)[OF len(3,4) s]]
    by (simp_all only: point arc edge_point_def fst_conv snd_conv; simp add: algebra_simps)+
  show ?thesis using mx_box_sound[OF ok a b] by simp
qed

lemma mx_travel_sound:
  assumes "mx_travel_ok pA pB M x h lo hi T"
    "0 \<le> s" "s \<le> 1" "pev lo s \<le> y" "y \<le> pev hi s"
  shows "0 < mx_Fx M (mx_point M (x + h * s) y)"
  using assms
proof (induction T arbitrary: x h lo hi s)
  case MX_Box then show ?case by (auto intro: mx_leaf_sound)
next
  case (MX_X L R)
  show ?case
  proof (cases "s \<le> 1 / 2")
    case True
    have "0 < mx_Fx M (mx_point M (x + (h / 2) * (2 * s)) y)"
      by (rule MX_X.IH(1)[of x "h / 2" "pcomp lo [0,1 / 2]" "pcomp hi [0,1 / 2]" "2 * s"])
         (use MX_X.prems True in auto)
    then show ?thesis by simp
  next
    case False
    have arg: "(1::real) / 2 + (1 / 2) * (2 * s - 1) = s"
      by (simp add: algebra_simps divide_simps)
    have xeq: "(x + h / 2) + (h / 2) * (2 * s - 1) = x + h * s"
      by (simp add: algebra_simps divide_simps)
    have "0 < mx_Fx M (mx_point M ((x + h / 2) + (h / 2) * (2 * s - 1)) y)"
      by (rule MX_X.IH(2)[of "x + h / 2" "h / 2" "pcomp lo [1 / 2,1 / 2]" "pcomp hi [1 / 2,1 / 2]" "2 * s - 1"])
         (use MX_X.prems False arg in \<open>auto simp: mult.commute intro: mult_left_mono\<close>)
    then show ?thesis by (simp only: xeq)
  qed
next
  case (MX_Y L R)
  let ?m = "smul (1/2) (padd lo hi)"
  from MX_Y.prems have sub: "mx_travel_ok pA pB M x h lo ?m L"
    "mx_travel_ok pA pB M x h ?m hi R" by (simp_all add: Let_def)
  show ?case
  proof (cases "y \<le> pev ?m s")
    case True then show ?thesis by (rule MX_Y.IH(1)[OF sub(1) MX_Y.prems(2-4)])
  next
    case False then have "pev ?m s \<le> y" by simp
    then show ?thesis by (rule MX_Y.IH(2)[OF sub(2) MX_Y.prems(2,3) _ MX_Y.prems(5)])
  qed
qed

lemma mx_derivs:
  assumes orb: "orbit_on I a b" and t: "t \<in> I"
  shows "((\<lambda>t. mx_x M (a t,b t)) has_real_derivative mx_Fx M (a t,b t)) (at t)"
    "((\<lambda>t. mx_y M (a t,b t)) has_real_derivative mx_Fy M (a t,b t)) (at t)"
proof -
  have da: "(a has_real_derivative Fa (a t) (b t)) (at t)"
    and db: "(b has_real_derivative Fb (a t) (b t)) (at t)"
    using orb t by (simp_all add: orbit_on_def Fa_def Fb_def)
  show "((\<lambda>t. mx_x M (a t,b t)) has_real_derivative mx_Fx M (a t,b t)) (at t)"
    "((\<lambda>t. mx_y M (a t,b t)) has_real_derivative mx_Fy M (a t,b t)) (at t)"
    by (cases M; simp; auto intro!: derivative_eq_intros da db)+
qed

end

datatype mx_fence = MX_Fence (mx_chart: mx_chart) (mx_start: real) (mx_step: real)
  (mx_low: "real list") (mx_high: "real list") (mx_cover: mx_cover)
  (mx_exit_low: real) (mx_exit_high: real)

definition mx_out where
  "mx_out F = (let C = mx_chart F; x = mx_start F + mx_step F in
    (mx_point C x (mx_exit_low F), mx_point C x (mx_exit_high F)))"

definition mx_inside where
  "mx_inside F z \<longleftrightarrow> (let s = (mx_x (mx_chart F) z - mx_start F) / mx_step F in
    0 \<le> s \<and> s \<le> 1 \<and> pev (mx_low F) s \<le> mx_y (mx_chart F) z \<and>
    mx_y (mx_chart F) z \<le> pev (mx_high F) s)"

definition mx_on_rung where
  "mx_on_rung R z \<longleftrightarrow> (\<exists>r\<in>{0..1}. z = edge_point (fst R) (snd R) r)"

definition mx_enter where
  "mx_enter F R = (let
      C = mx_chart F; h = mx_step F;
      s = (mx_x C (fst R) - mx_start F) / h;
      t = (mx_x C (snd R) - mx_start F) / h;
      v = mx_y C (fst R); w = mx_y C (snd R)
    in 0 \<le> s \<and> s \<le> 1 \<and> 0 \<le> t \<and> t \<le> 1 \<and>
      pos01 8 (psub [v,w - v] (pcomp (mx_low F) [s,t - s])) \<and>
      pos01 8 (psub (pcomp (mx_high F) [s,t - s]) [v,w - v]))"

definition mx_cell_ok where
  "mx_cell_ok A B R F = (let
       C = mx_chart F; x = mx_start F; h = mx_step F; l = mx_low F; u = mx_high F
     in 0 < h \<and> mx_chart_ok C \<and> pos01 8 (psub u l) \<and> mx_enter F R \<and>
      mx_exit_low F \<le> pev l 1 \<and> pev u 1 \<le> mx_exit_high F \<and>
      pos01 8 (mx_side A B C x h l) \<and> pos01 8 (smul (-1) (mx_side A B C x h u)) \<and>
      mx_travel_ok A B C x h l u (mx_cover F))"

lemma mx_coordinates_segment:
  "mx_x C (edge_point v w r) = (1 - r) * mx_x C v + r * mx_x C w"
  "mx_y C (edge_point v w r) = (1 - r) * mx_y C v + r * mx_y C w"
  by (cases C; cases v; cases w; simp add: edge_point_def algebra_simps)+

lemma mx_enter_sound:
  assumes "mx_enter F R" "mx_on_rung R z" "0 < mx_step F"
  shows "mx_inside F z"
proof -
  let ?C = "mx_chart F" let ?x = "mx_start F" let ?h = "mx_step F"
  let ?s = "(mx_x ?C (fst R) - ?x) / ?h" let ?t = "(mx_x ?C (snd R) - ?x) / ?h"
  let ?v = "mx_y ?C (fst R)" let ?w = "mx_y ?C (snd R)"
  from assms obtain r where r: "0 \<le> r" "r \<le> 1" "z = edge_point (fst R) (snd R) r"
    by (auto simp: mx_on_rung_def)
  from assms have bounds: "0 \<le> ?s" "?s \<le> 1" "0 \<le> ?t" "?t \<le> 1"
    and checks: "pos01 8 (psub [?v,?w - ?v] (pcomp (mx_low F) [?s,?t - ?s]))"
      "pos01 8 (psub (pcomp (mx_high F) [?s,?t - ?s]) [?v,?w - ?v])"
    by (simp_all add: mx_enter_def Let_def)
  have u: "(mx_x ?C z - ?x) / ?h = (1 - r) * ?s + r * ?t"
    unfolding r(3) mx_coordinates_segment using assms(3)
    by (simp add: field_simps algebra_simps)
  have range: "0 \<le> (1 - r) * ?s + r * ?t" "(1 - r) * ?s + r * ?t \<le> 1"
    by (rule mx_lerp_bounds[OF r(1,2) bounds(1,3,2,4)])+
  have v: "mx_y ?C z = (1 - r) * ?v + r * ?w" unfolding r(3) by (rule mx_coordinates_segment(2))
  have lerp: "s + r * (t - s) = (1 - r) * s + r * t" for s t :: real by (simp add: algebra_simps)
  have arg: "?s + r * (?t - ?s) = (1 - r) * ?s + r * ?t" by (rule lerp)
  from pos01_sound[OF checks(1) r(1,2)] pos01_sound[OF checks(2) r(1,2)]
  have "pev (mx_low F) ((1 - r) * ?s + r * ?t) \<le> mx_y ?C z"
    "mx_y ?C z \<le> pev (mx_high F) ((1 - r) * ?s + r * ?t)"
    by (simp only: pev_psub pev_pcomp pev.simps mult_zero_right add_0_right arg v;
        simp only: algebra_simps; linarith)+
  with range show ?thesis by (simp only: mx_inside_def Let_def u)
qed

context model
begin

lemma mx_side_ev:
  "pev (mx_side pA pB M x h p) s =
      h * mx_Fy M (mx_point M (x + h * s) (pev p s)) -
      pev (pder p) s * mx_Fx M (mx_point M (x + h * s) (pev p s))"
proof -
  have eq: "(pev (fst (mx_arc M [x,h] p)) s, pev (snd (mx_arc M [x,h] p)) s) =
      mx_point M (x + h * s) (pev p s)"
    using mx_arc_value[of M "[x,h]" p s] by (simp add: mult.commute)
  note a = arg_cong[OF eq, of fst, simplified]
  note b = arg_cong[OF eq, of snd, simplified]
  show ?thesis by (simp add: mx_side_def mx_rate_def mx_form_def split_def Let_def a b)
qed

lemma mx_cell_reaches:
  assumes orb: "orbit_on {t0..} a b" and ok: "mx_cell_ok pA pB R F"
    and enter: "mx_on_rung R (a t0,b t0)"
  shows "\<exists>T\<ge>t0. mx_on_rung (mx_out F) (a T,b T)"
proof -
  let ?M = "mx_chart F" let ?x = "mx_start F" let ?h = "mx_step F"
  let ?l = "mx_low F" let ?u = "mx_high F"
  let ?z = "\<lambda>t. (a t,b t)" let ?cx = "\<lambda>t. mx_x ?M (?z t)" let ?cy = "\<lambda>t. mx_y ?M (?z t)"
  let ?fx = "\<lambda>t. mx_Fx ?M (?z t)" let ?fy = "\<lambda>t. mx_Fy ?M (?z t)"
  let ?state = "\<lambda>z. mx_inside F z"
  let ?K = "Collect ?state"
  from ok have h: "0 < ?h" and chart: "mx_chart_ok ?M" and ent: "mx_enter F R"
    and width: "pos01 8 (psub ?u ?l)" and left: "pos01 8 (mx_side pA pB ?M ?x ?h ?l)"
    and right: "pos01 8 (smul (-1) (mx_side pA pB ?M ?x ?h ?u))"
    and travel: "mx_travel_ok pA pB ?M ?x ?h ?l ?u (mx_cover F)"
    and outside: "mx_exit_low F \<le> pev ?l 1" "pev ?u 1 \<le> mx_exit_high F"
    by (simp_all add: mx_cell_ok_def Let_def)
  have width': "pev ?l s < pev ?u s" if "0 \<le> s" "s \<le> 1" for s
    using pos01_sound[OF width that] by simp
  have c: "z = mx_point ?M x y" if "mx_x ?M z = x" "mx_y ?M z = y" for z x y
    using mx_inverse(1)[OF chart, of z] that by simp
  have intro': "?state z" if s: "0 \<le> s" "s \<le> 1" "mx_x ?M z = ?x + ?h * s"
      "pev ?l s \<le> mx_y ?M z" "mx_y ?M z \<le> pev ?u s" for s z
    using h s by (simp add: mx_inside_def)
  have elim': "\<exists>s\<in>{0..1}. z = mx_point ?M (?x + ?h * s) (mx_y ?M z) \<and>
      pev ?l s \<le> mx_y ?M z \<and> mx_y ?M z \<le> pev ?u s" if "?state z" for z
  proof -
    let ?s = "(mx_x ?M z - ?x) / ?h"
    have x: "mx_x ?M z = ?x + ?h * ?s" using h by simp
    show ?thesis by (intro bexI[of _ ?s]) (use that c[OF x refl] in \<open>auto simp: mx_inside_def Let_def\<close>)
  qed
  have init: "?state (?z t0)" by (rule mx_enter_sound[OF ent enter h])
  have cp: "compact ?K"
  proof -
    let ?I = "{0..1::real} \<times> {0..1::real}"
    let ?f = "\<lambda>(s,r). mx_point ?M (?x + ?h * s) ((1 - r) * pev ?l s + r * pev ?u s)"
    have con: "continuous_on ?I ?f"
    proof -
      have pe: "continuous_on S (\<lambda>z. pev p (fst z))" for S :: "(real \<times> real) set" and p
        by (rule continuous_on_compose2[where t=UNIV])
           (auto intro!: continuous_at_imp_continuous_on DERIV_isCont[OF pev_pder] continuous_intros)
      show ?thesis by (cases ?M; simp add: split_def; intro continuous_intros pe)
    qed
    have "?K = ?f ` ?I"
    proof (rule equalityI; rule subsetI)
      fix z assume "z \<in> ?K"
      then have z: "?state z" by simp
      from elim'[OF z] obtain s where s: "0 \<le> s" "s \<le> 1"
        "z = mx_point ?M (?x + ?h * s) (mx_y ?M z)"
        "pev ?l s \<le> mx_y ?M z" "mx_y ?M z \<le> pev ?u s" by auto
      obtain r where r: "0 \<le> r" "r \<le> 1" "mx_y ?M z = (1 - r) * pev ?l s + r * pev ?u s"
        by (rule mx_lerp_ex[OF s(4,5)])
      have "z = ?f (s,r)" using s(3) r(3) by simp
      then show "z \<in> ?f ` ?I" by (rule image_eqI) (use s r in auto)
    next
      fix z assume "z \<in> ?f ` ?I"
      then obtain sr where z: "z = ?f sr" and sr: "sr \<in> ?I" by blast
      obtain s r where xy: "sr = (s,r)" by (cases sr)
      with sr have sr: "0 \<le> s" "s \<le> 1" "0 \<le> r" "r \<le> 1" by auto
      let ?y = "(1 - r) * pev ?l s + r * pev ?u s"
      have lr: "pev ?l s \<le> ?y" "?y \<le> pev ?u s"
        by (rule mx_lerp_bounds[OF sr(3,4) order_refl less_imp_le[OF width'[OF sr(1,2)]]
            less_imp_le[OF width'[OF sr(1,2)]] order_refl])+
      have "?state (?f sr)"
        unfolding xy case_prod_conv
        by (rule intro'[OF sr(1,2)]) (simp_all add: mx_inverse[OF chart] lr)
      then show "z \<in> ?K" unfolding z by simp
    qed
    then show ?thesis using compact_continuous_image[OF con]
      by (simp add: compact_Times)
  qed
  have fpos: "0 < mx_Fx ?M z" if "?state z" for z
    using elim'[OF that] mx_travel_sound[OF travel] by fastforce
  have x0: "?cx t0 \<le> ?x + ?h"
  proof -
    from init have "(?cx t0 - ?x) / ?h \<le> 1" by (simp add: mx_inside_def Let_def)
    with h show ?thesis by (simp add: divide_le_eq)
  qed
  have stay: "?state (?z t)" if t: "t0 \<le> t" and bound: "\<And>v. t0 \<le> v \<Longrightarrow> v \<le> t \<Longrightarrow> ?cx v \<le> ?x + ?h" for t
  proof -
    let ?s0 = "(?cx t0 - ?x) / ?h"
    have tau: "0 \<le> ?s0" "?s0 \<le> 1" "pev ?l ?s0 \<le> ?cy t0" "?cy t0 \<le> pev ?u ?s0"
      using init by (simp_all add: mx_inside_def Let_def)
    obtain s where s: "0 \<le> s" "s \<le> 1" "?cx t = ?x + ?h * s" "pev ?l s \<le> ?cy t" "?cy t \<le> pev ?u s"
    proof (atomize_elim, rule funnel[where cx="?cx" and cy="?cy" and sg=1 and ?t0.0=t0 and T=t
        and ?s0.0="?s0" and fx="?fx" and fy="?fy"])
      show "(?cx has_real_derivative ?fx v) (at v)" "(?cy has_real_derivative ?fy v) (at v)"
        if "t0 \<le> v" "v \<le> t" for v using mx_derivs[OF orb, of v ?M] that by simp_all
      show "0 < 1 * ?h" "?cx t0 = ?x + ?h * ?s0" using h by simp_all
      show "0 \<le> ?s0" "?s0 \<le> 1" "pev ?l ?s0 \<le> ?cy t0" "?cy t0 \<le> pev ?u ?s0" by (rule tau)+
      show "1 * ?cx v \<le> 1 * (?x + ?h)" if "t0 \<le> v" "v \<le> t" for v using bound[OF that] by simp
      show "1 * (?h * ?fy v - pev (pder ?u) s * ?fx v) < 0"
        if "t0 \<le> v" "v < t" "0 \<le> s" "s \<le> 1" "?cx v = ?x + ?h * s" "?cy v = pev ?u s" for v s
        using pos01_sound[OF right that(3,4)] by (simp add: mx_side_ev c[OF that(5,6), symmetric])
      show "0 < 1 * (?h * ?fy v - pev (pder ?l) s * ?fx v)"
        if "t0 \<le> v" "v < t" "0 \<le> s" "s \<le> 1" "?cx v = ?x + ?h * s" "?cy v = pev ?l s" for v s
        using pos01_sound[OF left that(3,4)] by (simp add: mx_side_ev c[OF that(5,6), symmetric])
      show "0 < 1 * ?fx v" if "t0 \<le> v" "v < t" "?cx v = ?x" "pev ?l 0 \<le> ?cy v" "?cy v \<le> pev ?u 0" for v
        using fpos[OF intro'[of 0 "?z v"]] that by simp
      show "t0 \<le> t" "t \<le> t" using t by simp_all
    qed
    show ?thesis by (rule intro'[OF s])
  qed
  have cont: "isCont ?cx t" if "t0 \<le> t" for t
  proof -
    have "t \<in> {t0..}" using that by simp
    then show ?thesis by (rule DERIV_isCont[OF mx_derivs(1)[OF orb]])
  qed
  moreover have "\<exists>t\<ge>t0. ?x + ?h \<le> ?cx t"
  proof (rule ccontr)
    assume no: "\<not> ?thesis"
    have free: "Fa a b \<noteq> 0 \<or> Fb a b \<noteq> 0" if "(a,b) \<in> ?K" for a b
      using fpos[of "(a,b)"] that by auto
    from compact_no_stay[OF orb cp free] obtain t where t: "t0 \<le> t" "\<not>?state (?z t)" by auto
    have "?cx v \<le> ?x + ?h" if "t0 \<le> v" "v \<le> t" for v
    proof -
      have "\<not> ?x + ?h \<le> ?cx v" using no that(1) by blast
      then show ?thesis by simp
    qed
    from stay[OF t(1) this] t(2) show False by simp
  qed
  then obtain t where t: "t0 \<le> t" "?x + ?h \<le> ?cx t" by blast
  from first_hit[OF _ t(1) x0 t(2)] cont obtain T where T: "t0 \<le> T" "?cx T = ?x + ?h"
      "\<And>v. t0 \<le> v \<Longrightarrow> v \<le> T \<Longrightarrow> ?cx v \<le> ?x + ?h"
    by blast
  from stay[OF T(1,3)] T(2) h have y: "pev ?l 1 \<le> ?cy T" "?cy T \<le> pev ?u 1"
    by (simp_all add: mx_inside_def Let_def)
  have link: "?cy T \<in> {mx_exit_low F..mx_exit_high F}" using y outside by auto
  then obtain r where r: "r \<in> {0..1}" "?cy T = (1 - r) * mx_exit_low F + r * mx_exit_high F"
    using mx_lerp_ex[of "mx_exit_low F" "?cy T" "mx_exit_high F"] by auto
  have "?z T = edge_point (fst (mx_out F)) (snd (mx_out F)) r"
    using c[OF T(2) refl] by (simp only: mx_out_def Let_def fst_conv snd_conv r(2) mx_point_affine)
  then have "mx_on_rung (mx_out F) (?z T)" unfolding mx_on_rung_def
    by (intro bexI[of _ r]) (use r in simp_all)
  with T(1) show ?thesis by (intro exI[of _ T]) simp
qed

end

fun mx_chain_ok where
  "mx_chain_ok A B R [] = True"
| "mx_chain_ok A B R (F#Fs) = (mx_cell_ok A B R F \<and> mx_chain_ok A B (mx_out F) Fs)"

fun mx_chain_out where
  "mx_chain_out R [] = R"
| "mx_chain_out R (F#Fs) = mx_chain_out (mx_out F) Fs"

lemma mx_chain_out_append:
  "mx_chain_out R (Fs @ Gs) = mx_chain_out (mx_chain_out R Fs) Gs"
  by (induction Fs arbitrary: R) simp_all

lemma mx_chain_ok_append:
  "mx_chain_ok A B R (Fs @ Gs) \<longleftrightarrow>
    mx_chain_ok A B R Fs \<and> mx_chain_ok A B (mx_chain_out R Fs) Gs"
  by (induction Fs arbitrary: R) simp_all

context model
begin

lemma mx_chain_reaches:
  assumes "mx_chain_ok pA pB R Fs" "orbit_on {t0..} a b" "mx_on_rung R (a t0,b t0)"
  shows "\<exists>T\<ge>t0. mx_on_rung (mx_chain_out R Fs) (a T,b T)"
  using assms
proof (induction Fs arbitrary: R t0)
  case Nil then show ?case by auto
next
  case (Cons F Fs)
  from Cons.prems have "mx_cell_ok pA pB R F" "mx_chain_ok pA pB (mx_out F) Fs" by simp_all
  from mx_cell_reaches[OF Cons.prems(2) this(1) Cons.prems(3)] obtain t where t:
    "t0 \<le> t" "mx_on_rung (mx_out F) (a t,b t)" by blast
  have "orbit_on {t..} a b" by (rule orbit_on_subset[OF Cons.prems(2)]) (use t in auto)
  from Cons.IH[OF \<open>mx_chain_ok pA pB (mx_out F) Fs\<close> this t(2)] t(1)
  show ?case by (auto intro: order_trans)
qed

end

end
