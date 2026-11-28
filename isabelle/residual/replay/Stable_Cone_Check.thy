theory Stable_Cone_Check
  imports Stable_Infinity "HOL-Library.Interval"
begin

type_synonym bounds = "real interval"

abbreviation "iv a \<equiv> interval_of (a::real)"

definition box_iv :: "real \<times> real \<Rightarrow> bounds" where
  "box_iv p = (case Interval' (fst p) (snd p) of None \<Rightarrow> 0 | Some I \<Rightarrow> I)"

lemma box_iv_sound:
  "fst p \<le> x \<Longrightarrow> x \<le> snd p \<Longrightarrow> x \<in> set_of (box_iv p)"
  by (simp add: box_iv_def set_of_eq split: Interval'_splits)

fun iv_eval :: "bounds list \<Rightarrow> bounds \<Rightarrow> bounds" where
  "iv_eval [] Z = 0"
| "iv_eval (a # p) Z = a + Z * iv_eval p Z"

fun iv_add :: "bounds list \<Rightarrow> bounds list \<Rightarrow> bounds list" where
  "iv_add [] q = q"
| "iv_add p [] = p"
| "iv_add (a # p) (b # q) = (a + b) # iv_add p q"

lemma iv_eval_sound:
  assumes "list_all2 (\<lambda>c I. c \<in> set_of I) p P" "x \<in> set_of X"
  shows "pev p x \<in> set_of (iv_eval P X)"
  using assms
proof (induction rule: list_all2_induct)
  case Nil then show ?case by (simp add: set_of_eq)
next
  case (Cons a p A P)
  have "x * pev p x \<in> set_of (X * iv_eval P X)"
    by (rule times_in_intervalI[OF Cons.prems Cons.IH[OF Cons.prems]])
  from plus_in_intervalI[OF Cons.hyps(1) this] show ?case by simp
qed

lemma iv_add_sound:
  assumes "list_all2 (\<lambda>c I. c \<in> set_of I) p P" "list_all2 (\<lambda>c I. c \<in> set_of I) q Q"
  shows "list_all2 (\<lambda>c I. c \<in> set_of I) (padd p q) (iv_add P Q)"
  using assms
proof (induction arbitrary: q Q rule: list_all2_induct)
  case Nil then show ?case by simp
next
  case (Cons a p A P)
  then show ?case by (cases q; cases Q) (auto intro: plus_in_intervalI)
qed

lemma iv_scale_sound:
  assumes "list_all2 (\<lambda>c I. c \<in> set_of I) p P" "c \<in> set_of C"
  shows "list_all2 (\<lambda>c I. c \<in> set_of I) (smul c p) (map (\<lambda>I. C * I) P)"
  using assms by (induction rule: list_all2_induct) (auto simp: smul_def intro: times_in_intervalI)

fun iv_shift :: "bounds \<Rightarrow> real list \<Rightarrow> bounds list" where
  "iv_shift C [] = []"
| "iv_shift C (a # p) = (let q = iv_shift C p in if q = [] then [iv a] else iv_add [iv a] (iv_add (map (\<lambda>I. C * I) q) (0 # q)))"

lemma iv_shift_sound:
  assumes "c \<in> set_of C"
  shows "list_all2 (\<lambda>x I. x \<in> set_of I) (pcomp p [c,1]) (iv_shift C p)"
proof (induction p)
  case Nil then show ?case by simp
next
  case (Cons a p)
  note IH = Cons.IH
  let ?q = "pcomp p [c,1]"
  let ?Q = "iv_shift C p"
  have empty: "?Q = [] \<longleftrightarrow> ?q = []"
    using list_all2_lengthD[OF IH] by (cases ?q; cases ?Q) simp_all
  show ?case
  proof (cases ?q)
    case Nil
    then show ?thesis using empty by (simp add: set_of_eq)
  next
    case (Cons h t)
    then have cp: "pmul [c,1] ?q = padd (smul c ?q) (0 # ?q)"
      by (simp add: smul_def)
    have zero: "list_all2 (\<lambda>x I. x \<in> set_of I) (0 # ?q) (0 # ?Q)"
      using IH by (simp add: set_of_eq)
    have top: "list_all2 (\<lambda>x I. x \<in> set_of I) [a] [iv a]" by (simp add: set_of_eq)
    have "?Q \<noteq> []" using empty Cons by simp
    then show ?thesis using iv_add_sound[OF top iv_add_sound[OF iv_scale_sound[OF IH assms] zero]]
      by (simp only: iv_shift.simps pcomp.simps Let_def if_False cp)
  qed

qed

definition secant where "secant p c h = pev (tl (pcomp p [c,1])) h"

lemma secant_identity:
  "pev p (c + h) = pev p c + h * secant p c h"
proof -
  let ?p = "pcomp p [c,1]"
  have vv: "pev ?p h = pev p (c + h)" "pev ?p 0 = pev p c" by simp_all
  show ?thesis using vv unfolding secant_def by (cases ?p) auto
qed

lemma iv_secant_sound:
  assumes "c \<in> set_of C" "h \<in> set_of H"
  shows "secant p c h \<in> set_of (iv_eval (tl (iv_shift C p)) H)"
proof -
  have "list_all2 (\<lambda>x I. x \<in> set_of I) (tl (pcomp p [c,1])) (tl (iv_shift C p))"
    using iv_shift_sound[OF assms(1), of p]
    by (cases "pcomp p [c,1]"; cases "iv_shift C p") simp_all
  then show ?thesis unfolding secant_def by (rule iv_eval_sound[OF _ assms(2)])
qed

lemma iv_poly_sound:
  assumes "x \<in> set_of X"
  shows "pev p x \<in> set_of (iv_eval (map iv p) X)"
proof -
  have "list_all2 (\<lambda>x I. x \<in> set_of I) p (map iv p)" by (induction p) (simp_all add: set_of_eq)
  then show ?thesis by (rule iv_eval_sound[OF _ assms])
qed

definition cone_fx where
  "cone_fx A B X Y T V =
    (let H = T * V; a = X + T;
      DA = iv_eval (tl (iv_shift Y A)) H;
      DB = iv_eval (tl (iv_shift Y B)) H
    in iv 2 * (iv_eval (iv_shift Y A) H + V * (X * DA - DB)))"

definition cone_fy where
  "cone_fy A B X Y T V =
    (let H = T * V; a = X + T;
      Ap = pder A; Bp = pder B;
      DA = iv_eval (tl (iv_shift Y Ap)) H;
      DB = iv_eval (tl (iv_shift Y Bp)) H
    in V * ((a * a) * DA - iv 2 * a * DB) + (iv 2 * X + T) * iv_eval (map iv Ap) Y -
      iv 2 * iv_eval (map iv Bp) Y)"

abbreviation "asc_A A \<equiv> smul ( - 1) A"
abbreviation "asc_B B \<equiv> smul ( - 1) B"

lemma scaled_ascent_membership:
  assumes xc: "x \<in> set_of X" and yc: "y \<in> set_of Y"
    and tt: "t \<in> set_of T" and vv: "v \<in> set_of V" and t: "0 < t"
    and stat: "x * pev A y = pev B y"
      "x^2 * pev (pder A) y - 2 * x * pev (pder B) y = 0"
  shows "planar_field.Fa (pev (asc_A A)) (pev (asc_B B)) (x + t) (y + t * v) / t \<in> set_of (cone_fx A B X Y T V)"
    and "planar_field.Fb (pev (pder (asc_A A))) (pev (pder (asc_B B))) (x + t) (y + t * v) / t \<in> set_of (cone_fy A B X Y T V)"
proof -
  let ?H = "T * V"
  let ?a = "x + t"
  let ?b = "y + t * v"
  have H: "t * v \<in> set_of ?H" by (rule times_in_intervalI[OF tt vv])
  have along_A: "pev A ?b \<in> set_of (iv_eval (iv_shift Y A) ?H)"
    using iv_eval_sound[OF iv_shift_sound[OF yc, of A] H] by simp
  have fx: "planar_field.Fa (pev (asc_A A)) (pev (asc_B B)) ?a ?b / t =
    2 * (pev A ?b + v * (x * secant A y (t * v) - secant B y (t * v)))"
    using stat(1) t unfolding planar_field.Fa_def
    by (simp add: secant_identity[of A y "t * v"] secant_identity[of B y "t * v"]
        field_simps)
  have fy: "planar_field.Fb (pev (pder (asc_A A))) (pev (pder (asc_B B))) ?a ?b / t =
    v * (?a^2 * secant (pder A) y (t * v) - 2 * ?a * secant (pder B) y (t * v)) +
      (2 * x + t) * pev (pder A) y - 2 * pev (pder B) y"
  proof -
    have "planar_field.Fb (pev (pder (asc_A A))) (pev (pder (asc_B B))) ?a ?b =
          ?a^2 * pev (pder A) ?b - 2 * ?a * pev (pder B) ?b"
      by (simp add: planar_field.Fb_def pev_pder_smul algebra_simps zero_prod_def)
    also have "... =
      t * (v * (?a^2 * secant (pder A) y (t * v) - 2 * ?a * secant (pder B) y (t * v)) +
        (2 * x + t) * pev (pder A) y - 2 * pev (pder B) y)"
      using stat(2)
      by (simp add: secant_identity[of "pder A" y "t * v"] secant_identity[of "pder B" y "t * v"]
          power2_eq_square algebra_simps; linarith)
    finally show ?thesis using t by simp
  qed
  show "planar_field.Fa (pev (asc_A A)) (pev (asc_B B)) ?a ?b / t \<in> set_of (cone_fx A B X Y T V)"
    unfolding fx cone_fx_def Let_def
    by (intro times_in_intervalI plus_in_intervalI minus_in_intervalI
        iv_secant_sound[OF yc H] along_A xc vv in_interval_to_interval)
  show "planar_field.Fb (pev (pder (asc_A A))) (pev (pder (asc_B B))) ?a ?b / t \<in> set_of (cone_fy A B X Y T V)"
    unfolding fy cone_fy_def Let_def power2_eq_square
    by (intro times_in_intervalI plus_in_intervalI minus_in_intervalI
        iv_secant_sound[OF yc H] iv_poly_sound[OF yc] xc tt vv in_interval_to_interval)
qed

record stable_cone =
  c_root_b :: bool
  c_root_up :: bool
  c_a :: "real \<times> real"
  c_b :: "real \<times> real"
  c_v :: "real \<times> real"
  c_reach :: real
  c_exit :: real
  c_y :: "real \<times> real"

abbreviation "root_polynomial A B W \<equiv>
  (if c_root_b W then B else psub (pmul (pder A) B) (smul 2 (pmul (pder B) A)))"

definition stable_cone_ok where
  "stable_cone_ok A B W \<longleftrightarrow>
    (let C = box_iv (c_a W); Y = box_iv (c_b W); V = box_iv (c_v W);
      R = box_iv (0,c_reach W); S = iv (c_exit W) - C; I = Y + S * V;
      bl = fst (c_b W); bu = snd (c_b W); al = fst (c_a W); au = snd (c_a W);
      vl = fst (c_v W); vu = snd (c_v W)
    in bl < bu \<and> al \<le> au \<and> vl < vu \<and>
      0 < c_exit W - au \<and> c_exit W - al \<le> c_reach W \<and>
      fst (c_y W) \<le> lower I \<and> upper I \<le> snd (c_y W) \<and>
      root_ok 6 (root_polynomial A B W) bl bu (c_root_up W) \<and>
      pos_on 6 A bl bu \<and> neg_on 6 (pder (bn_p A B)) bl bu \<and>
      (if c_root_b W then al \<le> 0 \<and> 0 \<le> au else
        pos_on 6 (psub B (smul al A)) bl bu \<and> pos_on 6 (psub (smul au A) B) bl bu) \<and>
      0 < lower (cone_fx A B C Y R V) \<and>
      0 < lower (cone_fy A B C Y R (iv vl) - iv vl * cone_fx A B C Y R (iv vl)) \<and>
      upper (cone_fy A B C Y R (iv vu) - iv vu * cone_fx A B C Y R (iv vu)) < 0)"

theorem stable_cone_sound:
  assumes ok: "stable_cone_ok A B W"
  obtains a b m where
    "fst (c_b W) < b" "b < snd (c_b W)" "a = pev B b / pev A b"
    "model.hessian_det A B a b < 0"
    "model.gradient_flow_field (asc_A A) (asc_B B) (a,b) = 0"
    "a < c_exit W" "0 < m" "fst (c_v W) < snd (c_v W)"
    "\<And>t v. 0 < t \<Longrightarrow> t \<le> c_exit W - a \<Longrightarrow>
      fst (c_v W) \<le> v \<Longrightarrow> v \<le> snd (c_v W) \<Longrightarrow>
      m * t \<le> planar_field.Fa (pev (asc_A A)) (pev (asc_B B)) (a + t) (b + t * v)"
    "\<And>t. 0 < t \<Longrightarrow> t \<le> c_exit W - a \<Longrightarrow>
      0 < planar_field.Fb (pev (pder (asc_A A))) (pev (pder (asc_B B))) (a + t) (b + t * fst (c_v W)) -
        fst (c_v W) * planar_field.Fa (pev (asc_A A)) (pev (asc_B B)) (a + t) (b + t * fst (c_v W))"
    "\<And>t. 0 < t \<Longrightarrow> t \<le> c_exit W - a \<Longrightarrow>
      planar_field.Fb (pev (pder (asc_A A))) (pev (pder (asc_B B))) (a + t) (b + t * snd (c_v W)) -
        snd (c_v W) * planar_field.Fa (pev (asc_A A)) (pev (asc_B B)) (a + t) (b + t * snd (c_v W)) < 0"
    "\<And>v. fst (c_v W) \<le> v \<Longrightarrow> v \<le> snd (c_v W) \<Longrightarrow>
      fst (c_y W) \<le> b + (c_exit W - a) * v \<and> b + (c_exit W - a) * v \<le> snd (c_y W)"
proof -
  let ?bl = "fst (c_b W)" let ?bu = "snd (c_b W)"
  let ?al = "fst (c_a W)" let ?au = "snd (c_a W)"
  let ?vl = "fst (c_v W)" let ?vu = "snd (c_v W)"
  let ?C = "box_iv (c_a W)" let ?Y = "box_iv (c_b W)" let ?V = "box_iv (c_v W)"
  let ?R = "box_iv (0,c_reach W)"
  let ?x = "c_exit W"
  let ?F = "cone_fx A B ?C ?Y ?R"
  let ?G = "cone_fy A B ?C ?Y ?R"
  let ?I = "?Y + (iv ?x - ?C) * ?V"
  let ?A = "asc_A A" let ?B = "asc_B B"
  note checks = ok[unfolded stable_cone_ok_def Let_def]
  note box = checks[THEN conjunct1]
    checks[THEN conjunct2, THEN conjunct1]
    checks[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note geom = checks[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note reach = geom[THEN conjunct1] geom[THEN conjunct2, THEN conjunct1]
  note limits = geom[THEN conjunct2, THEN conjunct2]
  note out = limits[THEN conjunct1] limits[THEN conjunct2, THEN conjunct1]
  note roots = limits[THEN conjunct2, THEN conjunct2]
  note tests = roots[THEN conjunct1]
    roots[THEN conjunct2, THEN conjunct1]
    roots[THEN conjunct2, THEN conjunct2, THEN conjunct1]
    roots[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note sides = roots[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note geom = sides[THEN conjunct1] sides[THEN conjunct2, THEN conjunct1] sides[THEN conjunct2, THEN conjunct2]
  from root_ok_sound[OF tests(1) box(1)] obtain b where b:
    "?bl < b" "b < ?bu" "pev (root_polynomial A B W) b = 0" by blast
  have bb: "?bl \<le> b" "b \<le> ?bu" using b by auto
  have B: "pev (bn_p A B) b = 0" using b(3) by (cases "c_root_b W") (auto simp: bn_p_def)
  have A: "0 < pev A b" by (rule pos_on_sound[OF tests(2) bb])
  let ?a = "pev B b / pev A b"
  have ab': "?al \<le> ?a \<and> ?a \<le> ?au"
  proof (cases "c_root_b W")
    case True
    with b tests show ?thesis by simp_all
  next
    case False
    with tests(4) have lo: "pos_on 6 (psub B (smul ?al A)) ?bl ?bu"
      and hi: "pos_on 6 (psub (smul ?au A) B) ?bl ?bu" by simp_all
    from pos_on_sound[OF lo bb] pos_on_sound[OF hi bb]
    have "fst (c_a W) * pev A b < pev B b" "pev B b < snd (c_a W) * pev A b" by simp_all
    then show ?thesis using A
      by (simp add: le_divide_eq divide_le_eq less_imp_le)
  qed
  then have ab: "?al \<le> ?a" "?a \<le> ?au" by auto
  have det: "model.hessian_det A B ?a b < 0"
    using model.hessian_det_derivative[OF less_imp_neq[OF A, symmetric] B]
      neg_on_sound[OF tests(3) bb] A by (simp add: planar_field.a_star_def divide_neg_pos)
  have critical: "planar_field.Fa (pev A) (pev B) ?a b = 0" "planar_field.Fb (pev (pder A)) (pev (pder B)) ?a b = 0"
    using model.critical_iff[where a="?a" and pA=A and pB=B, OF less_imp_neq[OF A, symmetric]] B
    by (simp_all add: planar_field.a_star_def)
  have stat: "?a * pev A b = pev B b"
    "?a^2 * pev (pder A) b - 2 * ?a * pev (pder B) b = 0"
    using A critical(2) by (simp_all add: planar_field.Fb_def)
  have zero: "model.gradient_flow_field ?A ?B (?a,b) = 0"
    using critical by (simp add: model.gradient_flow_field_def planar_field.Fa_def planar_field.Fb_def pev_pder_smul algebra_simps zero_prod_def)
  have aX: "?a < ?x" using reach ab by linarith
  have xc: "?a \<in> set_of ?C" by (rule box_iv_sound[OF ab])
  have yc: "b \<in> set_of ?Y" by (rule box_iv_sound[OF bb])
  have rr: "t \<in> set_of ?R" if "0 < t" "t \<le> ?x - ?a" for t
    by (rule box_iv_sound) (use that reach ab in simp; linarith) +
  have mm: "lower (?F ?V) * t \<le> planar_field.Fa (pev ?A) (pev ?B) (?a + t) (b + t * v)"
    if t: "0 < t" "t \<le> ?x - ?a" and v: "?vl \<le> v" "v \<le> ?vu" for t v
    using scaled_ascent_membership(1)[OF xc yc rr[OF t] box_iv_sound[OF v] t(1) stat] t(1)
    by (simp add: set_of_eq le_divide_eq)
  have side: "(planar_field.Fb (pev (pder ?A)) (pev (pder ?B)) (?a + t) (b + t * v) - v * planar_field.Fa (pev ?A) (pev ?B) (?a + t) (b + t * v)) / t
    \<in> set_of (?G (iv v) - iv v * ?F (iv v))"
    if t: "0 < t" "t \<le> ?x - ?a" for t v
  proof -
    note field = scaled_ascent_membership[OF xc yc rr[OF t] in_interval_to_interval t(1) stat, of v]
    from minus_in_intervalI[OF field(2) times_in_intervalI[OF in_interval_to_interval field(1)], of v]
    show ?thesis by (simp add: diff_divide_distrib)
  qed
  have left: "0 < planar_field.Fb (pev (pder ?A)) (pev (pder ?B)) (?a + t) (b + t * ?vl) -
       ?vl * planar_field.Fa (pev ?A) (pev ?B) (?a + t) (b + t * ?vl)" if t: "0 < t" "t \<le> ?x - ?a" for t
  proof -
    let ?n = "planar_field.Fb (pev (pder ?A)) (pev (pder ?B)) (?a + t) (b + t * ?vl) -
       ?vl * planar_field.Fa (pev ?A) (pev ?B) (?a + t) (b + t * ?vl)"
    have "lower (?G (iv ?vl) - iv ?vl * ?F (iv ?vl)) \<le> ?n / t"
      using side[OF t, of ?vl] by (simp only: set_of_eq atLeastAtMost_iff; blast)
    from less_le_trans[OF geom(2) this] t(1) show ?thesis by (simp add: zero_less_divide_iff)
  qed
  have right: "planar_field.Fb (pev (pder ?A)) (pev (pder ?B)) (?a + t) (b + t * ?vu) -
       ?vu * planar_field.Fa (pev ?A) (pev ?B) (?a + t) (b + t * ?vu) < 0" if t: "0 < t" "t \<le> ?x - ?a" for t
  proof -
    let ?n = "planar_field.Fb (pev (pder ?A)) (pev (pder ?B)) (?a + t) (b + t * ?vu) -
       ?vu * planar_field.Fa (pev ?A) (pev ?B) (?a + t) (b + t * ?vu)"
    have "?n / t \<le> upper (?G (iv ?vu) - iv ?vu * ?F (iv ?vu))"
      using side[OF t, of ?vu] by (simp only: set_of_eq atLeastAtMost_iff; blast)
    from le_less_trans[OF this geom(3)] t(1) show ?thesis by (simp add: divide_less_0_iff)
  qed
  have y_end: "fst (c_y W) \<le> b + (?x - ?a) * v \<and> b + (?x - ?a) * v \<le> snd (c_y W)"
    if v: "?vl \<le> v" "v \<le> ?vu" for v
    using plus_in_intervalI[OF yc times_in_intervalI[OF
      minus_in_intervalI[OF in_interval_to_interval xc] box_iv_sound[OF v]], of ?x] out
    by (auto simp: set_of_eq intro: order_trans)
  show thesis by (rule that[OF b(1,2) refl det zero aX geom(1) box(3) mm left right y_end])
qed

end
