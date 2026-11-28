theory Wall_Taylor
  imports Wall_Transport
begin

text \<open>
  Each center polynomial is proposed by a Taylor solver. The checker uses
  its actual polynomial defect on the two fences and a positive travel
  bound through the strip. No Taylor truncation estimate is needed.
\<close>

datatype wall_cell = Wall_Cell
  (wc_start: real) (wc_step: real) (wc_center: "real list")
  (wc_radius: real) (wc_growth: real) (wc_box: "real \<times> real")

definition wc_lo where "wc_lo W = psub (wc_center W) [wc_radius W,wc_growth W]"
definition wc_hi where "wc_hi W = padd (wc_center W) [wc_radius W,wc_growth W]"
definition wc_entry where "wc_entry W = (wc_start W,pev (wc_lo W) 0,pev (wc_hi W) 0)"
definition wc_exit where
  "wc_exit W = (wc_start W + wc_step W,pev (wc_lo W) 1,pev (wc_hi W) 1)"

definition wall_speed_box where
  "wall_speed_box A B X Y =
    X * (iv 2 * iv_eval (map iv (pder B)) Y - X * iv_eval (map iv (pder A)) Y)"

lemma wall_speed_sound:
  assumes X: "x \<in> set_of X" and Y: "y \<in> set_of Y"
  shows "planar_field.Fb (pev (pder A)) (pev (pder B)) x y \<in>
    set_of (wall_speed_box A B X Y)"
proof -
  have a: "pev (pder A) y \<in> set_of (iv_eval (map iv (pder A)) Y)"
    and b: "pev (pder B) y \<in> set_of (iv_eval (map iv (pder B)) Y)"
    by (rule iv_poly_sound[OF Y])+
  have "x * (2 * pev (pder B) y - x * pev (pder A) y) \<in>
    set_of (wall_speed_box A B X Y)"
    unfolding wall_speed_box_def
    by (intro times_in_intervalI minus_in_intervalI X a b in_interval_to_interval)
  then show ?thesis by (simp add: planar_field.Fb_def power2_eq_square algebra_simps)
qed

definition wall_cell_ok where
  "wall_cell_ok A B W =
    (let l = wc_start W; h = wc_step W; P = [l,h];
         X = box_iv (wc_box W); Y = box_iv (l,l + h);
         L = iv_eval (map iv (wc_lo W)) (box_iv (0,1));
         U = iv_eval (map iv (wc_hi W)) (box_iv (0,1))
     in 0 < h \<and> fst (wc_box W) \<le> lower L \<and> upper U \<le> snd (wc_box W) \<and>
        0 < lower (wall_speed_box A B X Y) \<and>
        cross_pos01 0 A B (wc_lo W) P (-1) \<and>
        cross_pos01 0 A B (wc_hi W) P 1)"

definition wall_rung where
  "wall_rung R z \<longleftrightarrow> rung_contains R (snd z,fst z)"

context model
begin

definition wall_reaches where
  "wall_reaches R S \<longleftrightarrow>
    (\<forall>z. wall_rung R z \<longrightarrow>
     (\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 z \<and> wall_rung S (gradient.flow 0 z T) \<and>
      (0 < T \<longrightarrow> (\<forall>t\<in>{0..T}. 0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))))))"

lemma wall_link:
  "rung_subset R S \<Longrightarrow> wall_reaches R S"
  unfolding wall_reaches_def wall_rung_def
  by (intro allI impI exI[of _ 0])
     (simp add: rung_subset_sound gradient.existence_ivl_initial_time)

lemma wall_reaches_trans:
  assumes "wall_reaches R S" "wall_reaches S U"
  shows "wall_reaches R U"
proof (unfold wall_reaches_def, intro allI impI)
  fix z assume rz: "wall_rung R z"
  let ?w = "gradient.flow 0 z"
  from rz obtain t where t: "0 \<le> t" "t \<in> gradient.existence_ivl 0 z"
    "wall_rung S (?w t)" and t_speed: "0 < t \<Longrightarrow> u \<in> {0..t} \<Longrightarrow> 0 < Fb (fst (?w u)) (snd (?w u))" for u
    using assms(1) unfolding wall_reaches_def by blast
  let ?v = "gradient.flow 0 (?w t)"
  from t(3) obtain s where s: "0 \<le> s" "s \<in> gradient.existence_ivl 0 (?w t)"
    "wall_rung U (?v s)" and s_speed: "0 < s \<Longrightarrow> u \<in> {0..s} \<Longrightarrow> 0 < Fb (fst (?v u)) (snd (?v u))" for u
    using assms(2) unfolding wall_reaches_def by blast
  from ascent_flow_compose[OF t(2) s(2)] have ending: "t+s \<in> gradient.existence_ivl 0 z" "wall_rung U (?w (t+s))"
    using s(3) by auto
  have total: "0 \<le> t+s" using t(1) s(1) by simp
  have seg: "{0..t+s} \<subseteq> gradient.existence_ivl 0 z"
    using gradient.closed_segment_subset_existence_ivl[OF ending(1)] total
    by (simp add: closed_segment_eq_real_ivl)
  have speed: "0 < Fb (fst (?w u)) (snd (?w u))"
    if pos: "0 < t+s" and u: "u \<in> {0..t+s}" for u
  proof (cases "0 < t \<and> u \<le> t")
    case True
    then show ?thesis using u by (auto intro: t_speed)
  next
    case False
    have "0 < s" "u-t \<in> {0..s}" using False t(1) s(1) pos u by auto
    from s_speed[OF this] gradient_flow_rebase[OF t(2), of "u-t"] seg u
    show ?thesis by auto
  qed
  show "\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 z \<and> wall_rung U (?w T) \<and>
    (0 < T \<longrightarrow> (\<forall>u\<in>{0..T}. 0 < Fb (fst (?w u)) (snd (?w u))))"
    using total ending speed by blast
qed

lemma wall_taylor_cell_sound:
  assumes ok: "wall_cell_ok pA pB W"
  shows "wall_reaches (wc_entry W) (wc_exit W)"
proof -
  let ?l = "wc_start W"
  let ?h = "wc_step W"
  let ?L = "wc_lo W"
  let ?U = "wc_hi W"
  let ?a = "fst (wc_box W)"
  let ?b = "snd (wc_box W)"
  let ?K = "{?a..?b} \<times> {?l..?l + ?h}"
  let ?X = "box_iv (wc_box W)"
  let ?Y = "box_iv (?l,?l + ?h)"
  let ?c = "lower (wall_speed_box pA pB ?X ?Y)"
  from ok have h: "0 < ?h" and c: "0 < ?c"
    and box:
    "?a \<le> lower (iv_eval (map iv ?L) (box_iv (0,1)))"
    "upper (iv_eval (map iv ?U) (box_iv (0,1))) \<le> ?b"
    and cross:
    "cross_pos01 0 pA pB ?L [?l,?h] (-1)"
    "cross_pos01 0 pA pB ?U [?l,?h] 1"
    by (simp_all add: wall_cell_ok_def Let_def)
  have K: "compact ?K" by (intro compact_Times compact_Icc)
  have strip: "z \<in> ?K" if "wall_strip_state ?l ?h ?L ?U z" for z
  proof -
    from that obtain s where s: "0 \<le> s" "s \<le> 1" "snd z = ?l + ?h * s"
      "pev ?L s \<le> fst z" "fst z \<le> pev ?U s" by auto
    have S: "s \<in> set_of (box_iv (0,1))" by (rule box_iv_sound) (use s in simp_all)
    have a: "?a \<le> pev ?L s" and b: "pev ?U s \<le> ?b"
      using box iv_poly_sound[OF S, of ?L] iv_poly_sound[OF S, of ?U]
      by (auto simp: set_of_eq intro: order_trans)
    have w: "0 \<le> ?h * s" "?h * s \<le> ?h"
      using h s by (auto intro: mult_nonneg_nonneg mult_left_le)
    have "fst z \<in> {?a..?b}" using a b s(4,5) by (auto intro: order_trans)
    moreover have "snd z \<in> {?l..?l + ?h}" using w s(3) by simp
    ultimately show ?thesis by (simp add: mem_Times_iff)
  qed
  have rate: "?c \<le> Fb x y" if "wall_strip_state ?l ?h ?L ?U (x,y)" for x y
  proof -
    have bounds: "?a \<le> x" "x \<le> ?b" "?l \<le> y" "y \<le> ?l + ?h"
      using strip[OF that] by auto
    have Y: "y \<in> set_of ?Y" by (rule box_iv_sound) (use bounds in simp_all)
    from wall_speed_sound[OF box_iv_sound[OF bounds(1,2)] Y]
    show ?thesis by (simp add: set_of_eq)
  qed
  have walls: "0 < ?h * Fa (pev ?L s) (?l + ?h * s) - pev (pder ?L) s * Fb (pev ?L s) (?l + ?h * s)"
    "?h * Fa (pev ?U s) (?l + ?h * s) - pev (pder ?U) s * Fb (pev ?U s) (?l + ?h * s) < 0"
    if "s \<in> {0..1}" for s
  proof -
    have s: "0 \<le> s" "s \<le> 1" using that by auto
    show "0 < ?h * Fa (pev ?L s) (?l + ?h * s) - pev (pder ?L) s * Fb (pev ?L s) (?l + ?h * s)"
      using pos01_sound[OF cross(1)[unfolded cross_pos01_eq] s]
      by (simp add: crs_ev mult.commute)
    show "?h * Fa (pev ?U s) (?l + ?h * s) - pev (pder ?U) s * Fb (pev ?U s) (?l + ?h * s) < 0"
      using pos01_sound[OF cross(2)[unfolded cross_pos01_eq] s]
      by (simp add: crs_ev mult.commute)
  qed
  show ?thesis unfolding wall_reaches_def
  proof (intro allI impI)
    fix z assume "wall_rung (wc_entry W) z"
    then have entry: "snd z = ?l" "pev ?L 0 \<le> fst z" "fst z \<le> pev ?U 0"
      by (simp_all add: wall_rung_def wc_entry_def rung_contains_def)
    obtain t where t: "0 \<le> t" "t \<in> gradient.existence_ivl 0 z"
      "snd (gradient.flow 0 z t) = ?l + ?h"
      "\<forall>u\<in>{0..t}. wall_strip_state ?l ?h ?L ?U (gradient.flow 0 z u)"
      using wall_strip_exit[OF h c K strip rate walls entry] by blast
    have "wall_strip_state ?l ?h ?L ?U (gradient.flow 0 z t)" using t(1,4) by simp
    with t(3) obtain s where s: "?l + ?h = ?l + ?h * s"
      "pev ?L s \<le> fst (gradient.flow 0 z t)" "fst (gradient.flow 0 z t) \<le> pev ?U s" by auto
    have "s = 1" using h s(1) by auto
    have speed: "0 < Fb (fst (gradient.flow 0 z u)) (snd (gradient.flow 0 z u))"
      if "u \<in> {0..t}" for u
      using c rate[of "fst (gradient.flow 0 z u)" "snd (gradient.flow 0 z u)"] t(4) that
      by simp
    from s t \<open>s = 1\<close> speed
    show "\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 z \<and> wall_rung (wc_exit W) (gradient.flow 0 z T) \<and>
      (0 < T \<longrightarrow> (\<forall>u\<in>{0..T}. 0 < Fb (fst (gradient.flow 0 z u)) (snd (gradient.flow 0 z u))))"
      by (intro exI[of _ t]) (simp add: wall_rung_def wc_exit_def rung_contains_def)
  qed
qed

end

fun wall_cells_ok where
  "wall_cells_ok A B R [] S = rung_subset R S"
| "wall_cells_ok A B R (W # Ws) S =
    (rung_subset R (wc_entry W) \<and> wall_cell_ok A B W \<and> wall_cells_ok A B (wc_exit W) Ws S)"

context model
begin

lemma wall_taylor_chain_sound:
  "wall_cells_ok pA pB R Ws S \<Longrightarrow> wall_reaches R S"
proof (induction Ws arbitrary: R)
  case Nil then show ?case by (simp add: wall_link)
next
  case (Cons W Ws)
  from Cons.prems have link: "rung_subset R (wc_entry W)" and cell: "wall_cell_ok pA pB W"
    and rest: "wall_cells_ok pA pB (wc_exit W) Ws S" by simp_all
  show ?case by (rule wall_reaches_trans[OF wall_link[OF link]
      wall_reaches_trans[OF wall_taylor_cell_sound[OF cell] Cons.IH[OF rest]]])
qed

end

end
