theory Wall_Uniform
  imports Wall_Launch
begin

abbreviation wall_F where
  "wall_F A B \<equiv> planar_field.Fa (pev A) (pev B)"
abbreviation wall_G where
  "wall_G A B \<equiv> planar_field.Fb (pev (pder A)) (pev (pder B))"

lemma wall_scale_field:
  assumes "0 < p"
  shows "wall_F (smul p A) B (x/p) y = wall_F A B x y"
    "wall_G (smul p A) B (x/p) y = wall_G A B x y / p"
  using assms by (simp_all add: planar_field.Fa_def planar_field.Fb_def
      pev_pder_smul power2_eq_square field_simps algebra_simps)

fun wall_physical_rung where
  "wall_physical_rung p (t,l,u) = (t,l/p,u/p)"

fun wall_physical_launch where
  "wall_physical_launch p (Wall_Launch is_B up (xl,xh) Y e (slope_lo,slope_hi) R) =
    Wall_Launch is_B up (xl/p,xh/p) Y e (slope_lo/p,slope_hi/p) (wall_physical_rung p R)"

lemma wall_physical_launch_fields [simp]:
  "wl_y (wall_physical_launch p W) = wl_y W"
  "fst (wl_x (wall_physical_launch p W)) = fst (wl_x W)/p"
  "snd (wl_x (wall_physical_launch p W)) = snd (wl_x W)/p"
  "fst (wl_rung (wall_physical_launch p W)) = fst (wl_rung W)"
  "fst (wl_slopes (wall_physical_launch p W)) = fst (wl_slopes W)/p"
  "snd (wl_slopes (wall_physical_launch p W)) = snd (wl_slopes W)/p"
  by (cases W; auto split: prod.splits)+

lemma wall_physical_subset:
  "0 < p \<Longrightarrow> rung_subset R S \<Longrightarrow>
    rung_subset (wall_physical_rung p R) (wall_physical_rung p S)"
  by (auto simp: rung_subset_def divide_right_mono split: prod.splits)

definition wall_uniform_cross where
  "wall_uniform_cross A B h u v m =
    psub (pmul (pder u) (fb_p A B u v)) (smul (h * m) (fa_p A B u v))"

definition wall_uniform_cell_ok where
  "wall_uniform_cell_ok A B m n W =
    (let l = wc_start W; h = wc_step W; P = [l,h];
         X = box_iv (wc_box W); Y = box_iv (l,l + h);
         L = iv_eval (map iv (wc_lo W)) (box_iv (0,1));
         U = iv_eval (map iv (wc_hi W)) (box_iv (0,1))
     in 0 < h \<and> fst (wc_box W) \<le> lower L \<and> upper U \<le> snd (wc_box W) \<and>
        0 < lower (wall_speed_box A B X Y) \<and>
        pos01 0 (smul (-1) (wall_uniform_cross A B h (wc_lo W) P m)) \<and>
        pos01 0 (smul (-1) (wall_uniform_cross A B h (wc_lo W) P n)) \<and>
        pos01 0 (wall_uniform_cross A B h (wc_hi W) P m) \<and>
        pos01 0 (wall_uniform_cross A B h (wc_hi W) P n))"

lemma wall_uniform_walls:
  assumes m: "m \<le> p^2" "p^2 \<le> n" and t: "t \<in> {0..1}"
  assumes lo: "pos01 0 (smul (-1) (wall_uniform_cross A B h L [l,h] m))"
    "pos01 0 (smul (-1) (wall_uniform_cross A B h L [l,h] n))"
    and hi: "pos01 0 (wall_uniform_cross A B h U [l,h] m)"
    "pos01 0 (wall_uniform_cross A B h U [l,h] n)"
  shows "0 < h * p^2 * wall_F A B (pev L t) (l+h * t) -
    pev (pder L) t * wall_G A B (pev L t) (l+h * t)"
    "h * p^2 * wall_F A B (pev U t) (l+h * t) -
    pev (pder U) t * wall_G A B (pev U t) (l+h * t) < 0"
proof -
  interpret base: model A B 0 .
  have t': "0 \<le> t" "t \<le> 1" using t by simp_all
  note signs = pos01_sound[OF lo(1) t'] pos01_sound[OF lo(2) t']
               pos01_sound[OF hi(1) t'] pos01_sound[OF hi(2) t']
  show "0 < h * p^2 * wall_F A B (pev L t) (l+h * t) -
    pev (pder L) t * wall_G A B (pev L t) (l+h * t)"
    using between_pos[OF m, of "-(pev (pder L) t * wall_G A B (pev L t) (l+h * t))"
          "-(h * wall_F A B (pev L t) (l+h * t))"] signs(1,2)
    by (simp add: wall_uniform_cross_def algebra_simps)
  show "h * p^2 * wall_F A B (pev U t) (l+h * t) -
    pev (pder U) t * wall_G A B (pev U t) (l+h * t) < 0"
    using between_pos[OF m, of "pev (pder U) t * wall_G A B (pev U t) (l+h * t)"
          "h * wall_F A B (pev U t) (l+h * t)"] signs(3,4)
    by (simp add: wall_uniform_cross_def algebra_simps)
qed

definition wall_box_at where
  "wall_box_at W x y \<longleftrightarrow>
    wc_start W < y \<and> y \<le> wc_start W + wc_step W \<and>
    fst (wc_box W) \<le> x \<and> x \<le> snd (wc_box W)"

context
  fixes p :: real and A B :: "real list"
begin

interpretation field: model "smul p A" B 0 .

lemma wall_uniform_cell_path:
  assumes p: "0 < p" and mu: "m \<le> p^2" "p^2 \<le> n"
    and ok: "wall_uniform_cell_ok A B m n W"
  shows "\<forall>z. wall_rung (wall_physical_rung p (wc_entry W)) z \<longrightarrow>
    (\<exists>T\<ge>0. T \<in> field.gradient.existence_ivl 0 z \<and>
      wall_rung (wall_physical_rung p (wc_exit W)) (field.gradient.flow 0 z T) \<and>
      (\<forall>u\<in>{0..T}. let q = field.gradient.flow 0 z u in
        0 < wall_G (smul p A) B (fst q) (snd q)) \<and>
      (\<forall>u\<in>{0<..T}. let q = field.gradient.flow 0 z u in
        wall_box_at W (p * fst q) (snd q)))"
proof -
  let ?l = "wc_start W"
  let ?h = "wc_step W"
  let ?L = "wc_lo W"
  let ?U = "wc_hi W"
  let ?a = "fst (wc_box W)"
  let ?b = "snd (wc_box W)"
  let ?K = "{?a/p..?b/p} \<times> {?l..?l + ?h}"
  let ?X = "box_iv (wc_box W)"
  let ?Y = "box_iv (?l,?l + ?h)"
  let ?c = "lower (wall_speed_box A B ?X ?Y)"
  let ?PL = "smul (1/p) ?L"
  let ?PU = "smul (1/p) ?U"
  from ok have h: "0 < ?h" and c: "0 < ?c"
    and box: "?a \<le> lower (iv_eval (map iv ?L) (box_iv (0,1)))"
      "upper (iv_eval (map iv ?U) (box_iv (0,1))) \<le> ?b"
    and signs: "pos01 0 (smul (-1) (wall_uniform_cross A B ?h ?L [?l,?h] m))"
      "pos01 0 (smul (-1) (wall_uniform_cross A B ?h ?L [?l,?h] n))"
      "pos01 0 (wall_uniform_cross A B ?h ?U [?l,?h] m)"
      "pos01 0 (wall_uniform_cross A B ?h ?U [?l,?h] n)"
    unfolding wall_uniform_cell_ok_def Let_def by blast+
  have K: "compact ?K" by (intro compact_Times compact_Icc)
  have strip: "z \<in> ?K" if "wall_strip_state ?l ?h ?PL ?PU z" for z
  proof -
    from that obtain s where s: "s \<in> {0..1}" "snd z = ?l + ?h * s"
      "pev ?PL s \<le> fst z" "fst z \<le> pev ?PU s" by blast
    have S: "s \<in> set_of (box_iv (0,1))" by (rule box_iv_sound) (use s in simp_all)
    have bounds: "?a \<le> pev ?L s" "pev ?U s \<le> ?b"
      using box iv_poly_sound[OF S, of ?L] iv_poly_sound[OF S, of ?U]
      by (auto simp: set_of_eq intro: order_trans)
    have "?a/p \<le> fst z" "fst z \<le> ?b/p"
      using divide_right_mono[OF bounds(1), of p] divide_right_mono[OF bounds(2), of p]
        p s(3,4) by (auto intro: order_trans)
    moreover have "snd z \<in> {?l..?l + ?h}"
      using h s by (auto intro: mult_nonneg_nonneg mult_left_le)
    ultimately show ?thesis by (simp add: mem_Times_iff)
  qed
  have rate: "?c/p \<le> field.Fb x y" if "wall_strip_state ?l ?h ?PL ?PU (x,y)" for x y
  proof -
    have bounds: "?a \<le> p * x" "p * x \<le> ?b" "?l \<le> y" "y \<le> ?l + ?h"
      using strip[OF that] p by (auto simp: divide_le_eq le_divide_eq mult.commute)
    have Y: "y \<in> set_of ?Y" by (rule box_iv_sound) (use bounds in simp_all)
    have "?c \<le> wall_G A B (p * x) y"
      using wall_speed_sound[OF box_iv_sound[OF bounds(1,2)] Y] by (simp add: set_of_eq)
    from divide_right_mono[OF this less_imp_le[OF p]]
    show ?thesis using wall_scale_field(2)[OF p, of A B "p * x" y] p by simp
  qed
  have walls: "0 < ?h * field.Fa (pev ?PL s) (?l + ?h * s) -
    pev (pder ?PL) s * field.Fb (pev ?PL s) (?l + ?h * s)"
    "?h * field.Fa (pev ?PU s) (?l + ?h * s) -
    pev (pder ?PU) s * field.Fb (pev ?PU s) (?l + ?h * s) < 0"
    if "s \<in> {0..1}" for s
  proof -
    note W = wall_uniform_walls[OF mu that signs]
    show "0 < ?h * field.Fa (pev ?PL s) (?l + ?h * s) -
      pev (pder ?PL) s * field.Fb (pev ?PL s) (?l + ?h * s)"
      using W(1) p
      by (simp add: pev_pder_smul wall_scale_field field_simps power2_eq_square algebra_simps)
    show "?h * field.Fa (pev ?PU s) (?l + ?h * s) -
      pev (pder ?PU) s * field.Fb (pev ?PU s) (?l + ?h * s) < 0"
      using W(2) p
      by (simp add: pev_pder_smul wall_scale_field field_simps power2_eq_square algebra_simps)
  qed

  show ?thesis unfolding Let_def
  proof (intro allI impI)
    fix z assume "wall_rung (wall_physical_rung p (wc_entry W)) z"
    then have entry: "snd z = ?l" "pev ?PL 0 \<le> fst z" "fst z \<le> pev ?PU 0"
      by (simp_all add: wall_rung_def wc_entry_def rung_contains_def)
    obtain t where t: "0 \<le> t" "t \<in> field.gradient.existence_ivl 0 z"
      "snd (field.gradient.flow 0 z t) = ?l + ?h"
      "\<forall>u\<in>{0..t}. wall_strip_state ?l ?h ?PL ?PU (field.gradient.flow 0 z u)"
      using field.wall_strip_exit[OF h divide_pos_pos[OF c p] K strip rate walls entry] by blast
    let ?flow = "field.gradient.flow 0 z"
    have "wall_strip_state ?l ?h ?PL ?PU (?flow t)" using t(1,4) by simp
    with t(3) obtain s where s: "?l + ?h = ?l + ?h * s"
      "pev ?PL s \<le> fst (?flow t)" "fst (?flow t) \<le> pev ?PU s" by auto
    have one: "s = 1" using h s(1) by auto
    have dom: "{0..t} \<subseteq> field.gradient.existence_ivl 0 z"
      using field.gradient.closed_segment_subset_existence_ivl[OF t(2)] t(1)
      by (simp add: closed_segment_eq_real_ivl)
    have box_at: "wall_box_at W (p * fst (?flow u)) (snd (?flow u))"
      if u: "u \<in> {0<..t}" for u
    proof -
      let ?Y = "\<lambda>s. snd (?flow s)"
      have strict: "snd (?flow 0) < snd (?flow u)"
      proof (rule DERIV_pos_imp_increasing[where f="?Y" and a=0 and b=u])
        show "0 < u" using u by simp
        fix a assume a: "0 \<le> a" "a \<le> u"
        have iv: "a \<in> {0..t}" using a u by auto
        have "(?Y has_real_derivative field.Fb (fst (?flow a)) (?Y a)) (at a)"
          using field.gradient_flow_orbit[of "{a}" 0 z] dom iv
          by (auto simp: field.orbit_on_def field.Fb_def)
        moreover have "0 < field.Fb (fst (?flow a)) (?Y a)"
          using rate[of "fst (?flow a)" "?Y a"] t(4) iv divide_pos_pos[OF c p] by auto
        ultimately show "\<exists>d. (?Y has_real_derivative d) (at a) \<and> 0 < d" by blast
      qed
      have region: "?flow u \<in> ?K" using strip[of "?flow u"] t(4) u by auto
      from strict region entry p show ?thesis
        by (auto simp: wall_box_at_def divide_le_eq le_divide_eq mult.commute)
    qed
    have speed: "0 < field.Fb (fst (?flow u)) (snd (?flow u))"
      if u: "u \<in> {0..t}" for u
      using rate[of "fst (?flow u)" "snd (?flow u)"] t(4) u divide_pos_pos[OF c p] by auto
    from box_at speed s t one show "\<exists>T\<ge>0. T \<in> field.gradient.existence_ivl 0 z \<and>
      wall_rung (wall_physical_rung p (wc_exit W)) (?flow T) \<and>
      (\<forall>u\<in>{0..T}. 0 < field.Fb (fst (?flow u)) (snd (?flow u))) \<and>
      (\<forall>u\<in>{0<..T}. wall_box_at W (p * fst (?flow u)) (snd (?flow u)))"
      by (intro exI[of _ t]) (simp add: wall_rung_def wc_exit_def rung_contains_def)
  qed
qed

end

lemma wall_uniform_cell_sound:
  assumes p: "0 < p" and mu: "m \<le> p^2" "p^2 \<le> n"
    and ok: "wall_uniform_cell_ok A B m n W"
  shows "model.wall_reaches (smul p A) B (wall_physical_rung p (wc_entry W))
      (wall_physical_rung p (wc_exit W))"
proof -
  interpret field: model "smul p A" B 0 .
  from wall_uniform_cell_path[OF assms] show ?thesis
    unfolding field.wall_reaches_def Let_def by blast
qed

fun wall_uniform_cells_ok where
  "wall_uniform_cells_ok A B m n R [] S = rung_subset R S"
| "wall_uniform_cells_ok A B m n R (W # Ws) S =
    (rung_subset R (wc_entry W) \<and> wall_uniform_cell_ok A B m n W \<and>
     wall_uniform_cells_ok A B m n (wc_exit W) Ws S)"

lemma wall_uniform_chain_sound:
  assumes p: "0 < p" and mu: "m \<le> p^2" "p^2 \<le> n"
    and checks: "wall_uniform_cells_ok A B m n R Ws S"
  shows "model.wall_reaches (smul p A) B (wall_physical_rung p R) (wall_physical_rung p S)"
  using checks
proof (induction Ws arbitrary: R)
  case Nil
  then show ?case by (auto intro: model.wall_link wall_physical_subset[OF p])
next
  case (Cons W Ws)
  from Cons.prems have link: "rung_subset R (wc_entry W)" and cell: "wall_uniform_cell_ok A B m n W"
    and rest: "wall_uniform_cells_ok A B m n (wc_exit W) Ws S" by simp_all
  show ?case
    by (rule model.wall_reaches_trans[OF model.wall_link[OF wall_physical_subset[OF p link]]
          model.wall_reaches_trans[OF wall_uniform_cell_sound[OF p mu cell] Cons.IH[OF rest]]])
qed


definition wall_uniform_launch_ok where
  "wall_uniform_launch_ok A B m n W =
    (let X = box_iv (wl_x W); Y = box_iv (wl_y W); M = box_iv (m,n);
         a = fst (wl_y W); b = snd (wl_y W); V = box_iv (wl_slopes W);
         v0 = fst (wl_slopes W); v1 = snd (wl_slopes W);
         r = fst (wl_rung W); R = box_iv (0,wl_reach W);
         P = (if wl_broot W then B else bn_p A B);
         E = X + (iv r - Y)*V;
         AA = wall_ivp A Y; BB = wall_ivp B Y
     in a < b \<and> fst (wl_x W) \<le> snd (wl_x W) \<and> v0 < v1 \<and>
        b < r \<and> r - a \<le> wl_reach W \<and>
        root_ok 0 P a b (wl_up W) \<and>
        (0 < lower AA \<or> upper AA < 0) \<and>
        upper (AA * wall_ivp (pder (bn_p A B)) Y) < 0 \<and>
        (if wl_broot W then fst (wl_x W) \<le> 0 \<and> 0 \<le> snd (wl_x W)
         else 0 \<le> lower (AA * (BB - iv (fst (wl_x W)) * AA)) \<and>
              0 \<le> lower (AA * (iv (snd (wl_x W)) * AA - BB))) \<and>
        fst (snd (wl_rung W)) \<le> lower E \<and> upper E \<le> snd (snd (wl_rung W)) \<and>
        0 < lower (wall_launch_b A B X Y R V) \<and>
        0 < lower (M * wall_launch_a A B X Y R (iv v0) - iv v0 * wall_launch_b A B X Y R (iv v0)) \<and>
        upper (M * wall_launch_a A B X Y R (iv v1) - iv v1 * wall_launch_b A B X Y R (iv v1)) < 0)"

lemma wall_pder_smul:
  "pder (smul p A) = smul p (pder A)"
  by (induction A) (simp_all add: smul_Cons smul_padd)

lemma wall_scale_hessian:
  assumes "0 < p"
  shows "model.hessian_det (smul p A) B (x/p) y = model.hessian_det A B x y"
  using assms by (simp add: model.hessian_det_def wall_pder_smul field_simps
      power2_eq_square algebra_simps)

context model
begin

definition wall_launch_at where
  "wall_launch_at W R q z \<longleftrightarrow>
    fst (wl_y W) < snd q \<and> snd q < snd (wl_y W) \<and> hessian_det (fst q) (snd q) < 0 \<and>
    fst (wl_x W) \<le> fst q \<and> fst q \<le> snd (wl_x W) \<and>
    gradient_flow_field q = 0 \<and> wall_rung R z \<and> {..0} \<subseteq> gradient.existence_ivl 0 z \<and>
    (gradient.flow 0 z \<longlongrightarrow> q) at_bot \<and> snd z = fst (wl_rung W) \<and>
    wall_past_cone (snd q) (fst q) (fst (wl_rung W)) (fst (wl_slopes W)) (snd (wl_slopes W)) z"

end

lemma wall_uniform_launch_sound:
  assumes p: "0 < p" and mu: "m \<le> p^2" "p^2 \<le> n"
    and ok: "wall_uniform_launch_ok A B m n W"
  shows "\<exists>q z. model.wall_launch_at (smul p A) B (wall_physical_launch p W)
    (wall_physical_rung p (wl_rung W)) q z"
proof -
  interpret base: model A B 0 .
  interpret field: model "smul p A" B 0 .
  let ?a = "fst (wl_y W)"
  let ?b = "snd (wl_y W)"
  let ?X = "box_iv (wl_x W)"
  let ?Y = "box_iv (wl_y W)"
  let ?V = "box_iv (wl_slopes W)"
  let ?lo = "fst (wl_slopes W)"
  let ?hi = "snd (wl_slopes W)"
  let ?r = "fst (wl_rung W)"
  let ?R = "box_iv (0,wl_reach W)"
  let ?P = "if wl_broot W then B else bn_p A B"
  let ?AA = "wall_ivp A ?Y"
  let ?BB = "wall_ivp B ?Y"
  let ?E = "?X + (iv ?r - ?Y) * ?V"
  let ?F = "wall_launch_a A B ?X ?Y ?R"
  let ?G = "wall_launch_b A B ?X ?Y ?R"
  let ?M = "box_iv (m,n)"
  from ok have root: "root_ok 0 ?P ?a ?b (wl_up W)" "?a < ?b"
    and geo: "?lo < ?hi" "?b < ?r" "?r - ?a \<le> wl_reach W"
    and nozero: "0 < lower ?AA \<or> upper ?AA < 0"
    and det: "upper (?AA * wall_ivp (pder (bn_p A B)) ?Y) < 0"
    and xbox: "if wl_broot W then fst (wl_x W) \<le> 0 \<and> 0 \<le> snd (wl_x W)
      else 0 \<le> lower (?AA * (?BB - iv (fst (wl_x W)) * ?AA)) \<and>
      0 \<le> lower (?AA * (iv (snd (wl_x W)) * ?AA - ?BB))"
    and out: "fst (snd (wl_rung W)) \<le> lower ?E" "upper ?E \<le> snd (snd (wl_rung W))"
    and tests: "0 < lower (?G ?V)"
      "0 < lower (?M * ?F (iv ?lo) - iv ?lo * ?G (iv ?lo))"
      "upper (?M * ?F (iv ?hi) - iv ?hi * ?G (iv ?hi)) < 0"
    by (simp_all add: wall_uniform_launch_ok_def Let_def)
  from root_ok_sound[OF root] obtain y where y: "?a < y" "y < ?b" "pev ?P y = 0" by blast
  have Y: "y \<in> set_of ?Y" by (rule box_iv_sound) (use y in auto)
  have bn: "pev (bn_p A B) y = 0" using y(3) by (cases "wl_broot W") (simp_all add: bn_p_def)
  note A = iv_poly_sound[OF Y, of A]
  have nz: "0 \<notin> set_of ?AA" using nozero by (auto simp: set_of_eq)
  have nzA: "pev A y \<noteq> 0" using A nz by auto
  let ?x = "base.a_star y"
  have x_bounds: "fst (wl_x W) \<le> ?x \<and> ?x \<le> snd (wl_x W)"
  proof (cases "wl_broot W")
    case True then show ?thesis
      using xbox y(3) by (simp_all add: base.a_star_def)
  next
    case False
    note B = iv_poly_sound[OF Y, of B]
    have lower: "pev A y * (pev B y - fst (wl_x W) * pev A y) \<in>
      set_of (?AA * (?BB - iv (fst (wl_x W)) * ?AA))"
      by (intro times_in_intervalI minus_in_intervalI A B in_interval_to_interval)
    have upper: "pev A y * (snd (wl_x W) * pev A y - pev B y) \<in>
      set_of (?AA * (iv (snd (wl_x W)) * ?AA - ?BB))"
      by (intro times_in_intervalI minus_in_intervalI A B in_interval_to_interval)
    have bounds: "0 \<le> pev A y * (pev B y - fst (wl_x W) * pev A y)"
      "0 \<le> pev A y * (snd (wl_x W) * pev A y - pev B y)"
      using lower upper xbox False by (auto simp: set_of_eq intro: order_trans)
    show ?thesis
      using bounds nzA by (auto simp: base.a_star_def mult_le_0_iff zero_le_mult_iff
        le_divide_eq divide_le_eq diff_ge_0_iff_ge mult.commute)
  qed
  have X: "?x \<in> set_of ?X" by (rule box_iv_sound) (use x_bounds in auto)
  have critical: "base.Fa ?x y = 0" "base.Fb ?x y = 0" using base.critical_iff[OF nzA, of ?x] bn by simp_all
  have stat: "field.gradient_flow_field (?x/p,y) = 0"
    by (simp add: field.gradient_flow_field_def zero_prod_def wall_scale_field[OF p] critical)
  have product: "pev A y * pev (pder (bn_p A B)) y < 0"
    using times_in_intervalI[OF A iv_poly_sound[OF Y, of "pder (bn_p A B)"]]
      det by (auto simp: set_of_eq intro: le_less_trans)
  have neg: "field.hessian_det (?x/p) y < 0"
    unfolding wall_scale_hessian[OF p] base.hessian_det_derivative[OF nzA bn]
    using product by (auto simp: mult_less_0_iff divide_less_0_iff)
  have reach: "y < ?r" using y geo by simp
  have M: "p^2 \<in> set_of ?M" by (rule box_iv_sound) (use mu in simp_all)
  have inside: "t \<in> set_of ?R" if "0 < t" "t \<le> ?r - y" for t
    by (rule box_iv_sound) (use y geo that in auto)
  have rate: "lower (?G ?V) * t \<le> base.Fb (?x + t * v) (y + t)"
    if t: "0 < t" "t \<le> ?r - y" and v: "?lo \<le> v" "v \<le> ?hi" for t v
    using base.wall_launch_field(2)[OF X Y inside[OF t] box_iv_sound[OF v] t(1) critical] t(1)
    by (simp add: set_of_eq le_divide_eq)
  have side: "(p^2 * base.Fa (?x + t * v) (y + t) - v * base.Fb (?x + t * v) (y + t))/t
      \<in> set_of (?M * ?F (iv v) - iv v * ?G (iv v))"
    if t: "0 < t" "t \<le> ?r - y" for t v
  proof -
    note f = base.wall_launch_field[OF X Y inside[OF t] in_interval_to_interval t(1) critical, of v]
    from minus_in_intervalI[OF times_in_intervalI[OF M f(1)]
        times_in_intervalI[OF in_interval_to_interval f(2)], of v]
    show ?thesis by (simp add: diff_divide_distrib)
  qed
  have lo: "0 < p^2 * base.Fa (?x + t * ?lo) (y + t) - ?lo * base.Fb (?x + t * ?lo) (y + t)"
    if "0 < t" "t \<le> ?r - y" for t
  proof -
    let ?D = "p^2 * base.Fa (?x + t * ?lo) (y + t) - ?lo * base.Fb (?x + t * ?lo) (y + t)"
    have "lower (?M * ?F (iv ?lo) - iv ?lo * ?G (iv ?lo)) \<le> ?D/t"
      using side[OF that, of ?lo] by (simp only: set_of_eq atLeastAtMost_iff; blast)
    from less_le_trans[OF tests(2) this] that(1) show ?thesis by (simp add: zero_less_divide_iff)
  qed
  have hi: "p^2 * base.Fa (?x + t * ?hi) (y + t) - ?hi * base.Fb (?x + t * ?hi) (y + t) < 0"
    if "0 < t" "t \<le> ?r - y" for t
  proof -
    let ?D = "p^2 * base.Fa (?x + t * ?hi) (y + t) - ?hi * base.Fb (?x + t * ?hi) (y + t)"
    have "?D/t \<le> upper (?M * ?F (iv ?hi) - iv ?hi * ?G (iv ?hi))"
      using side[OF that, of ?hi] by (simp only: set_of_eq atLeastAtMost_iff; blast)
    from le_less_trans[OF this tests(3)] that(1) show ?thesis by (simp add: divide_less_0_iff)
  qed
  have rate': "(lower (?G ?V)/p) * t \<le> field.Fb (?x/p + t * v) (y + t)"
    if t: "0 < t" "t \<le> ?r - y" and v: "?lo/p \<le> v" "v \<le> ?hi/p" for t v
  proof -
    have vv: "?lo \<le> p * v" "p * v \<le> ?hi" using v p by (simp_all add: divide_le_eq le_divide_eq mult.commute)
    from divide_right_mono[OF rate[OF t vv] less_imp_le[OF p]]
    show ?thesis using wall_scale_field(2)[OF p, of A B "?x + t * (p * v)" "y + t"] p
      by (simp add: add_divide_distrib mult_ac)
  qed
  have slope_order: "?lo/p < ?hi/p" by (rule divide_strict_right_mono[OF geo(1) p])
  have scale_residual: "p^2 * (field.Fa (?x/p + t * (v/p)) (y + t) -
      (v/p) * field.Fb (?x/p + t * (v/p)) (y + t)) =
      p^2 * base.Fa (?x + t * v) (y + t) - v * base.Fb (?x + t * v) (y + t)" for t v
  proof -
    have coord: "?x/p + t * (v/p) = (?x + t * v)/p" by (simp add: add_divide_distrib)
    show ?thesis unfolding coord using p
      by (simp add: wall_scale_field[OF p] power2_eq_square field_simps)
  qed
  have cone_lo: "0 < field.Fa (?x/p + t * (?lo/p)) (y + t) - (?lo/p) * field.Fb (?x/p + t * (?lo/p)) (y + t)"
    if t: "0 < t" "t \<le> ?r - y" for t
    using lo[OF t] p unfolding scale_residual[symmetric] by (simp add: zero_less_mult_iff)
  have cone_hi: "field.Fa (?x/p + t * (?hi/p)) (y + t) - (?hi/p) * field.Fb (?x/p + t * (?hi/p)) (y + t) < 0"
    if t: "0 < t" "t \<le> ?r - y" for t
    using hi[OF t] p unfolding scale_residual[symmetric] by (simp add: mult_less_0_iff)
  obtain z where z: "snd z = ?r" "?x/p + (?r - y) * (?lo/p) \<le> fst z"
    "fst z \<le> ?x/p + (?r - y) * (?hi/p)" "{..0} \<subseteq> field.gradient.existence_ivl 0 z"
    "(field.gradient.flow 0 z \<longlongrightarrow> (?x/p,y)) at_bot"
    "field.wall_past_cone y (?x/p) ?r (?lo/p) (?hi/p) z"
    using field.wall_cone_launch[OF stat reach slope_order divide_pos_pos[OF tests(1) p] rate' cone_lo cone_hi]
    by blast
  have v: "?lo \<le> (p * fst z - ?x)/(?r - y)" "(p * fst z - ?x)/(?r - y) \<le> ?hi"
    using z reach p by (simp_all add: le_divide_eq divide_le_eq field_simps algebra_simps)
  have "p * fst z \<in> set_of ?E"
    using plus_in_intervalI[OF X times_in_intervalI[OF minus_in_intervalI[OF in_interval_to_interval Y]
      box_iv_sound[OF v]], of ?r] reach by simp
  then have "wall_rung (wall_physical_rung p (wl_rung W)) z"
    using z out p by (cases "wl_rung W")
      (auto simp: wall_rung_def rung_contains_def set_of_eq le_divide_eq divide_le_eq mult.commute intro: order_trans)
  moreover have "fst (wl_x W)/p \<le> ?x/p" "?x/p \<le> snd (wl_x W)/p"
    using x_bounds p by (auto intro: divide_right_mono)
  ultimately show ?thesis using y neg stat z unfolding field.wall_launch_at_def
    by (intro exI[of _ "(?x/p,y)"] exI[of _ z]) simp
qed


context model
begin

lemma wall_launch_then_reaches:
  assumes launch: "wall_launch_at W R q z" and cells: "wall_reaches R S"
  shows "\<exists>s. wall_shot_at W S s"
proof -
  from launch obtain x y where q: "q = (x,y)" by (cases q) blast
  from launch have saddle: "fst (wl_y W) < y" "y < snd (wl_y W)" "hessian_det x y < 0"
      "gradient_flow_field (x,y) = 0"
      "fst (wl_x W) \<le> x" "x \<le> snd (wl_x W)"
    and z: "wall_rung R z" "{..0} \<subseteq> gradient.existence_ivl 0 z"
      "(gradient.flow 0 z \<longlongrightarrow> (x,y)) at_bot"
      "wall_past_cone y x (fst (wl_rung W)) (fst (wl_slopes W)) (snd (wl_slopes W)) z"
      "snd z = fst (wl_rung W)"
    unfolding wall_launch_at_def q by auto
  from cells z(1) obtain T where T: "0 \<le> T" "T \<in> gradient.existence_ivl 0 z"
    "wall_rung S (gradient.flow 0 z T)"
    "0 < T \<Longrightarrow> \<forall>t\<in>{0..T}. 0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))"
    unfolding wall_reaches_def by blast
  have forward: "{0..T} \<subseteq> gradient.existence_ivl 0 z"
    using gradient.closed_segment_subset_existence_ivl[OF T(2)] T(1)
    by (simp add: closed_segment_eq_real_ivl)
  have "{..T} \<subseteq> gradient.existence_ivl 0 z"
  proof
    fix t assume "t \<in> {..T}"
    then have "t \<in> {..0} \<or> t \<in> {0..T}" by auto
    with z(2) forward show "t \<in> gradient.existence_ivl 0 z" by blast
  qed
  with saddle z T wall_shot_forward_speed[OF z(4) T(1,4)]
  show ?thesis unfolding wall_shot_at_def by blast
qed

end

lemma wall_uniform_shot_sound:
  assumes p: "0 < p" and mu: "m \<le> p^2" "p^2 \<le> n"
    and launch: "wall_uniform_launch_ok A B m n W"
    and reaches: "model.wall_reaches (smul p A) B (wall_physical_rung p (wl_rung W))
      (wall_physical_rung p S)"
  shows "\<exists>s. model.wall_shot_at (smul p A) B (wall_physical_launch p W)
    (wall_physical_rung p S) s"
  using wall_uniform_launch_sound[OF p mu launch] reaches by (blast intro: model.wall_launch_then_reaches)

end
