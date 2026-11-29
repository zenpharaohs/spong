theory Pocket3_D10_Checked_Reference
  imports "Pocket3_D10_Exact_Strip"
begin

context
  fixes P Q :: "real list" and p :: real
begin

interpretation N: model P Q 0 .
interpretation F: model "smul p P" Q 0 .

lemma checked_shot_past_sign:
  assumes p: "0 < p" and sign: "e = 1 \<or> e = -1"
    and K: "0 \<le> K" and M: "0 \<le> M"
    and launch: "wall_ratio_launch_ok P Q e M W"
    and uniform: "wall_uniform_launch_ok P Q m n W"
    and reach: "fst (wl_rung W) - fst (wl_y W) \<le> wl_reach W"
    and boxes: "list_all (wall_ratio_box_ok P Q e K M) Ws"
    and transport: "F.wall_reaches_in (\<lambda>z. wall_boxes_at Ws (p * fst z) (snd z))
       (wall_physical_rung p (wl_rung W)) (wall_physical_rung p S)"
    and shot: "F.wall_shot_at (wall_physical_launch p W) (wall_physical_rung p S) q"
  shows "\<And>t. t \<le> 0 \<Longrightarrow> 0 < e * F.Fa (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
    and "\<And>t. t \<le> 0 \<Longrightarrow> 0 < F.Fb (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
proof -
  from shot obtain x y z T where stat: "F.gradient_flow_field (x,y) = 0"
    and saddle: "fst (wl_y W) < y" "y < snd (wl_y W)"
      "fst (wl_x W)/p \<le> x" "x \<le> snd (wl_x W)/p"
    and T: "0 \<le> T" "{..T} \<subseteq> F.gradient.existence_ivl 0 z"
      "q = F.gradient.flow 0 z T"
      "wall_rung (wall_physical_rung p S) q"
    and z: "snd z = fst (wl_rung W)"
      "F.wall_past_cone y x (fst (wl_rung W)) (fst (wl_slopes W)/p) (snd (wl_slopes W)/p) z"
    and speed: "\<forall>t\<in>{0..T}. 0 < F.Fb (fst (F.gradient.flow 0 z t)) (snd (F.gradient.flow 0 z t))"
    unfolding F.wall_shot_at_def by auto
  let ?f = "F.gradient.flow 0 z"
  let ?a = "\<lambda>t. fst (?f t)"
  let ?b = "\<lambda>t. snd (?f t)"
  have nstat: "N.gradient_flow_field (p * x,y) = 0"
    using stat wall_scale_field[OF p, of P Q "p * x" y] p
    by (auto simp: N.gradient_flow_field_def F.gradient_flow_field_def zero_prod_def)
  have s: "wall_saddle_at P Q W (p * x) y" using nstat saddle p
    by (auto simp: wall_saddle_at_def divide_le_eq le_divide_eq mult.commute)
  have start: "wall_rung (wall_physical_rung p (wl_rung W)) z"
  proof -
    let ?X = "box_iv (wl_x W)"
    let ?Y = "box_iv (wl_y W)"
    let ?V = "box_iv (wl_slopes W)"
    let ?r = "fst (wl_rung W)"
    let ?E = "?X + (iv ?r - ?Y) * ?V"
    from uniform have out: "fst (snd (wl_rung W)) \<le> Interval.lower ?E" "Interval.upper ?E \<le> snd (snd (wl_rung W))"
      and r: "snd (wl_y W) < ?r" by (simp_all add: wall_uniform_launch_ok_def Let_def)
    from saddle r have yr: "y < ?r" by linarith
    from z(2) z(1) have a: "x + (?r-y)*(fst (wl_slopes W)/p) \<le> fst z"
      "fst z \<le> x + (?r-y)*(snd (wl_slopes W)/p)"
      unfolding F.wall_past_cone_def Let_def using order_refl[of 0] by fastforce+
    have v: "fst (wl_slopes W) \<le> (p * fst z-p * x)/(?r-y)"
      "(p * fst z-p * x)/(?r-y) \<le> snd (wl_slopes W)"
      using a yr p by (simp_all add: le_divide_eq divide_le_eq field_simps algebra_simps)
    have X: "p * x \<in> set_of ?X" using saddle p by (intro box_iv_sound) (auto simp: divide_le_eq le_divide_eq mult.commute)
    have Y: "y \<in> set_of ?Y" by (rule box_iv_sound) (use saddle in auto)
    have "p * fst z \<in> set_of ?E"
      using plus_in_intervalI[OF X times_in_intervalI[OF minus_in_intervalI[OF in_interval_to_interval Y]
        box_iv_sound[OF v]], of ?r] yr by simp
    then show ?thesis using z(1) out p by (cases "wl_rung W")
      (auto simp: wall_rung_def rung_contains_def set_of_eq le_divide_eq divide_le_eq mult.commute intro: order_trans)
  qed
  from transport start obtain H where H: "0 \<le> H" "H \<in> F.gradient.existence_ivl 0 z"
    "wall_rung (wall_physical_rung p S) (?f H)"
    and tube: "\<And>t. t \<in> {0<..H} \<Longrightarrow> wall_boxes_at Ws (p * ?a t) (?b t)"
    unfolding F.wall_reaches_in_def by blast
  have hit: "?b H = ?b T" using H(3) T(4)
    unfolding T(3) wall_rung_def rung_contains_def
    by (cases "wall_physical_rung p S") (auto split: prod.splits)
  have box: "wall_ratio_box_ok P Q e K M V" if "V \<in> set Ws" for V
    using boxes that by (simp add: list_all_iff)
  have box_sign: "0 < e * F.Fa (?a t) (?b t)" "0 < F.Fb (?a t) (?b t)"
    if t: "t \<in> {0<..H}" for t
  proof -
    from tube[OF t] obtain V where V: "V \<in> set Ws" "wall_box_at V (p * ?a t) (?b t)"
      by blast
    note bounds = N.wall_ratio_box_sound[OF box[OF V(1)] V(2) K M]
    from bounds wall_scale_field[OF p, of P Q "p * ?a t" "?b t"] p sign
    show "0 < e * F.Fa (?a t) (?b t)" "0 < F.Fb (?a t) (?b t)"
      by (auto simp: zero_less_mult_iff zero_less_divide_iff)
  qed
  have Tm: "T \<in> F.gradient.existence_ivl 0 z" using T by auto
  have between: "{0..max H T} \<subseteq> F.gradient.existence_ivl 0 z"
    using F.gradient.closed_segment_subset_existence_ivl[OF H(2)]
      F.gradient.closed_segment_subset_existence_ivl[OF Tm] T(1) H(1)
    by (auto simp: closed_segment_eq_real_ivl max_def)
  have monotone: "strict_mono_on {0..max H T} ?b"
  proof (rule strict_mono_onI)
    fix v w assume v: "v \<in> {0..max H T}" and w: "w \<in> {0..max H T}" and vw: "v < w"
    show "?b v < ?b w"
    proof (rule DERIV_pos_imp_increasing[OF vw])
      fix u assume u: "v \<le> u" "u \<le> w"
      have U: "u \<in> {0..max H T}" using v w u by auto
      have "(?b has_real_derivative F.Fb (?a u) (?b u)) (at u)"
        using F.gradient_flow_orbit[OF between] U by (simp add: F.orbit_on_def F.Fb_def)
      moreover have "0 < F.Fb (?a u) (?b u)"
      proof (cases "u \<le> T")
        case True
        with U speed show ?thesis by auto
      next
        case False
        then have "u \<in> {0<..H}" using U T(1) by (fastforce simp: max_def split: if_splits)
        then show ?thesis by (rule box_sign(2))
      qed
      ultimately show "\<exists>D. (?b has_real_derivative D) (at u) \<and> 0 < D" by blast
    qed
  qed
  have eq: "H=T"
    using inj_onD[OF strict_mono_on_imp_inj_on[OF monotone] hit] H(1) T(1) by simp
  have past_sign: "0 < e * F.Fa (?a t) (?b t) \<and> 0 < F.Fb (?a t) (?b t)"
    if t: "t \<le> T" for t
  proof (cases "t \<le> 0")
    case True
    then have cone: "y < ?b t" "?b t \<le> fst (wl_rung W)"
      "x + (?b t-y)*(fst (wl_slopes W)/p) \<le> ?a t"
      "?a t \<le> x + (?b t-y)*(snd (wl_slopes W)/p)"
      "0 < F.Fb (?a t) (?b t)"
      using z(2) unfolding F.wall_past_cone_def Let_def by blast+
    from mult_left_mono[OF cone(3) less_imp_le[OF p]] mult_left_mono[OF cone(4) less_imp_le[OF p]] cone(2) p
    have tube': "wall_graph_tube W Ws (p * x) y (p*?a t) (?b t)"
      by (simp add: wall_graph_tube_def distrib_left mult_ac)
    note rate = N.wall_tube_ratio(1)[OF K M launch reach box s cone(1) tube']
    from rate wall_scale_field[OF p, of P Q "p * ?a t" "?b t"] p cone(5) sign
    show ?thesis by (auto simp: zero_less_mult_iff zero_less_divide_iff)
  next
    case False
    with t eq have "t \<in> {0<..H}" by simp
    from box_sign[OF this] show ?thesis by blast
  qed
  fix t :: real assume t: "t \<le> 0"
  have "T+t \<in> F.gradient.existence_ivl 0 z" using T(2) t by auto
  from F.gradient_flow_rebase[OF Tm this] T(3)
  have rebase: "F.gradient.flow 0 q t = ?f (T+t)" by simp
  have "T+t \<le> T" using t by simp
  from past_sign[OF this] show
    "0 < e * F.Fa (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
    "0 < F.Fb (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
    unfolding rebase by blast+
qed

end

context
  fixes P Q :: "real list" and C :: real
begin

interpretation F: model P Q C .

interpretation rev: model "wall_reverse_poly P" "wall_reverse_poly Q" C .

lemma wall_connection_field_sign:
  assumes conn: "F.wall_connecting_orbit W V q"
    and past: "\<And>t. t \<le> 0 \<Longrightarrow> 0 < F.Fa (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
      "\<And>t. t \<le> 0 \<Longrightarrow> 0 < F.Fb (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
    and reflected: "{..0} \<subseteq> rev.gradient.existence_ivl 0 q"
    and rev: "\<And>t. t \<le> 0 \<Longrightarrow> rev.Fa (fst (rev.gradient.flow 0 q t)) (snd (rev.gradient.flow 0 q t)) < 0"
      "\<And>t. t \<le> 0 \<Longrightarrow> 0 < rev.Fb (fst (rev.gradient.flow 0 q t)) (snd (rev.gradient.flow 0 q t))"
  shows "0 < F.Fa (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
    "0 < F.Fb (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
proof -
  have pos: "0 < F.Fa (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t)) \<and>
      0 < F.Fb (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
  proof (cases "t \<le> 0")
    case True
    from past[OF True] show ?thesis by blast
  next
    case False
    then have t: "0 \<le> t" by simp
    from conn have sect: "snd q = 0" unfolding F.wall_connecting_orbit_def by blast
    have refl: "wall_reflect_point q = q" using sect by (cases q) (simp add: wall_reflect_point_def)
    have eq: "F.gradient.flow 0 q t = wall_reflect_point (rev.gradient.flow 0 q (-t))"
      by (rule F.wall_reverse_past(2)[OF reflected, unfolded refl, OF t])
    have nt: "-t \<le> 0" using t by simp
    from rev[OF nt] F.wall_reverse_field[of "rev.gradient.flow 0 q (-t)"] show ?thesis
      unfolding eq by (simp add: F.gradient_flow_field_def rev.gradient_flow_field_def uminus_prod_def wall_reflect_point_def)
  qed
  then show "0 < F.Fa (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))"
    "0 < F.Fb (fst (F.gradient.flow 0 q t)) (snd (F.gradient.flow 0 q t))" by blast+
qed

end

context fixes p :: real
begin

interpretation Chart1: model "smul p Pocket3_D10_Wall_Uniform.A" "Pocket3_D10_Wall_Uniform.B" 0 .
interpretation Left1: model "smul p Pocket3_D10_Wall_Uniform.A0" "Pocket3_D10_Wall_Uniform.B0" 0 .
interpretation Right1: model "smul p Pocket3_D10_Wall_Uniform.A1" "Pocket3_D10_Wall_Uniform.B1" 0 .
interpretation Reflected1: model "wall_reverse_poly (smul p Pocket3_D10_Wall_Uniform.A)" "wall_reverse_poly Pocket3_D10_Wall_Uniform.B" 0 .

lemma wall1_chart_speed:
  assumes p: "p \<in> {Pocket3_D10_Wall_Uniform.L..Pocket3_D10_Wall_Uniform.R}"
    and match: "Pocket3_D10_Wall.crossing0 p = Pocket3_D10_Wall.crossing1 p"
  shows "0 < Chart1.Fa (fst (Chart1.gradient.flow 0 (Pocket3_D10_Wall.crossing0 p) t))
                         (snd (Chart1.gradient.flow 0 (Pocket3_D10_Wall.crossing0 p) t))"
    "0 < Chart1.Fb (fst (Chart1.gradient.flow 0 (Pocket3_D10_Wall.crossing0 p) t))
                    (snd (Chart1.gradient.flow 0 (Pocket3_D10_Wall.crossing0 p) t))"
proof -
  let ?q = "Pocket3_D10_Wall.crossing0 p"
  note pp = Pocket3_D10_Wall_Uniform.p_range[OF p]
  have K: "0 \<le> (65536::real)" and M: "0 \<le> (4::real)" by simp_all
  have s0: "(1::real) = 1 \<or> (1::real) = -1" and s1: "(-1::real) = 1 \<or> (-1::real) = -1" by simp_all
  note transport0 = wall_uniform_boxes_sound[OF pp Pocket3_D10_Wall_Uniform.through_cells_0_5]
  note transport1 = wall_uniform_boxes_sound[OF pp Pocket3_D10_Wall_Uniform.through_cells_1_5]
  note left = checked_shot_past_sign[OF pp(1) s0 K M Pocket3_D10_Wall_Uniform.cone0(1) Pocket3_D10_Wall_Uniform.launch_ok0
    Pocket3_D10_Wall_Uniform.cone0(2) Pocket3_D10_Wall_Uniform.bounds0 transport0 Pocket3_D10_Wall.crossing_shot0[OF p]]
  note right = checked_shot_past_sign[OF pp(1) s1 K M Pocket3_D10_Wall_Uniform.cone1(1) Pocket3_D10_Wall_Uniform.launch_ok1
    Pocket3_D10_Wall_Uniform.cone1(2) Pocket3_D10_Wall_Uniform.bounds1 transport1 Pocket3_D10_Wall.crossing_shot1[OF p]]
  have A0: "Pocket3_D10_Wall_Uniform.A0 = Pocket3_D10_Wall_Uniform.A" and B0: "Pocket3_D10_Wall_Uniform.B0 = Pocket3_D10_Wall_Uniform.B"
    by (simp_all add: Pocket3_D10_Wall_Uniform.A0_def Pocket3_D10_Wall_Uniform.B0_def smul_unit)
  have A1: "smul p Pocket3_D10_Wall_Uniform.A1 = wall_reverse_poly (smul p Pocket3_D10_Wall_Uniform.A)"
    and B1: "Pocket3_D10_Wall_Uniform.B1 = wall_reverse_poly Pocket3_D10_Wall_Uniform.B"
    by (simp_all add: Pocket3_D10_Wall_Uniform.A1_def Pocket3_D10_Wall_Uniform.B1_def pcomp_smul smul_smul_eq)
  have rs: "Reflected1.wall_shot_at (wall_physical_launch p Pocket3_D10_Wall_Uniform.launch1)
      (wall_physical_rung p Pocket3_D10_Wall_Uniform.section1) ?q"
    using Pocket3_D10_Wall.crossing_shot1[OF p] unfolding A1 B1 match .
  have re: "{..0} \<subseteq> Reflected1.gradient.existence_ivl 0 ?q"
    using Reflected1.wall_shot_at_rebase[OF rs] by blast
  have pl: "0 < Chart1.Fa (fst (Chart1.gradient.flow 0 ?q t)) (snd (Chart1.gradient.flow 0 ?q t))"
    "0 < Chart1.Fb (fst (Chart1.gradient.flow 0 ?q t)) (snd (Chart1.gradient.flow 0 ?q t))"
    if "t \<le> 0" for t
    using left[OF that] unfolding A0 B0 by simp_all
  have pr: "Reflected1.Fa (fst (Reflected1.gradient.flow 0 ?q t)) (snd (Reflected1.gradient.flow 0 ?q t)) < 0"
    "0 < Reflected1.Fb (fst (Reflected1.gradient.flow 0 ?q t)) (snd (Reflected1.gradient.flow 0 ?q t))"
    if "t \<le> 0" for t
    using right[OF that] unfolding A1 B1 match by simp_all
  note joined = wall_connection_field_sign[OF Pocket3_D10_Wall.wall_crossing_orbit[OF p match] pl re pr, simplified, of t]
  show "0 < Chart1.Fa (fst (Chart1.gradient.flow 0 (Pocket3_D10_Wall.crossing0 p) t))
                         (snd (Chart1.gradient.flow 0 (Pocket3_D10_Wall.crossing0 p) t))" by (rule joined(1))
  show "0 < Chart1.Fb (fst (Chart1.gradient.flow 0 (Pocket3_D10_Wall.crossing0 p) t))
                    (snd (Chart1.gradient.flow 0 (Pocket3_D10_Wall.crossing0 p) t))" by (rule joined(2))
qed

end

context fixes p :: real
begin

interpretation Chart2: model "smul p Pocket3_D10_Second_Wall_Uniform.A" "Pocket3_D10_Second_Wall_Uniform.B" 0 .
interpretation Left2: model "smul p Pocket3_D10_Second_Wall_Uniform.A0" "Pocket3_D10_Second_Wall_Uniform.B0" 0 .
interpretation Right2: model "smul p Pocket3_D10_Second_Wall_Uniform.A1" "Pocket3_D10_Second_Wall_Uniform.B1" 0 .
interpretation Reflected2: model "wall_reverse_poly (smul p Pocket3_D10_Second_Wall_Uniform.A)" "wall_reverse_poly Pocket3_D10_Second_Wall_Uniform.B" 0 .

lemma wall2_chart_speed:
  assumes p: "p \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}"
    and match: "Pocket3_D10_Second_Wall.crossing0 p = Pocket3_D10_Second_Wall.crossing1 p"
  shows "0 < Chart2.Fa (fst (Chart2.gradient.flow 0 (Pocket3_D10_Second_Wall.crossing0 p) t))
                         (snd (Chart2.gradient.flow 0 (Pocket3_D10_Second_Wall.crossing0 p) t))"
    "0 < Chart2.Fb (fst (Chart2.gradient.flow 0 (Pocket3_D10_Second_Wall.crossing0 p) t))
                    (snd (Chart2.gradient.flow 0 (Pocket3_D10_Second_Wall.crossing0 p) t))"
proof -
  let ?q = "Pocket3_D10_Second_Wall.crossing0 p"
  note pp = Pocket3_D10_Second_Wall_Uniform.p_range[OF p]
  have K: "0 \<le> (16777216::real)" and M: "0 \<le> (4::real)" by simp_all
  have s0: "(1::real) = 1 \<or> (1::real) = -1" and s1: "(-1::real) = 1 \<or> (-1::real) = -1" by simp_all
  note transport0 = wall_uniform_boxes_sound[OF pp Pocket3_D10_Second_Wall_Uniform.through_cells_0_4]
  note transport1 = wall_uniform_boxes_sound[OF pp Pocket3_D10_Second_Wall_Uniform.through_cells_1_9]
  note left = checked_shot_past_sign[OF pp(1) s0 K M Pocket3_D10_Second_Wall_Uniform.cone0(1) Pocket3_D10_Second_Wall_Uniform.launch_ok0
    Pocket3_D10_Second_Wall_Uniform.cone0(2) Pocket3_D10_Second_Wall_Uniform.bounds0 transport0 Pocket3_D10_Second_Wall.crossing_shot0[OF p]]
  note right = checked_shot_past_sign[OF pp(1) s1 K M Pocket3_D10_Second_Wall_Uniform.cone1(1) Pocket3_D10_Second_Wall_Uniform.launch_ok1
    Pocket3_D10_Second_Wall_Uniform.cone1(2) Pocket3_D10_Second_Wall_Uniform.bounds1 transport1 Pocket3_D10_Second_Wall.crossing_shot1[OF p]]
  have A0: "Pocket3_D10_Second_Wall_Uniform.A0 = Pocket3_D10_Second_Wall_Uniform.A" and B0: "Pocket3_D10_Second_Wall_Uniform.B0 = Pocket3_D10_Second_Wall_Uniform.B"
    by (simp_all add: Pocket3_D10_Second_Wall_Uniform.A0_def Pocket3_D10_Second_Wall_Uniform.B0_def smul_unit)
  have A1: "smul p Pocket3_D10_Second_Wall_Uniform.A1 = wall_reverse_poly (smul p Pocket3_D10_Second_Wall_Uniform.A)"
    and B1: "Pocket3_D10_Second_Wall_Uniform.B1 = wall_reverse_poly Pocket3_D10_Second_Wall_Uniform.B"
    by (simp_all add: Pocket3_D10_Second_Wall_Uniform.A1_def Pocket3_D10_Second_Wall_Uniform.B1_def pcomp_smul smul_smul_eq)
  have rs: "Reflected2.wall_shot_at (wall_physical_launch p Pocket3_D10_Second_Wall_Uniform.launch1)
      (wall_physical_rung p Pocket3_D10_Second_Wall_Uniform.section1) ?q"
    using Pocket3_D10_Second_Wall.crossing_shot1[OF p] unfolding A1 B1 match .
  have re: "{..0} \<subseteq> Reflected2.gradient.existence_ivl 0 ?q"
    using Reflected2.wall_shot_at_rebase[OF rs] by blast
  have pl: "0 < Chart2.Fa (fst (Chart2.gradient.flow 0 ?q t)) (snd (Chart2.gradient.flow 0 ?q t))"
    "0 < Chart2.Fb (fst (Chart2.gradient.flow 0 ?q t)) (snd (Chart2.gradient.flow 0 ?q t))"
    if "t \<le> 0" for t
    using left[OF that] unfolding A0 B0 by simp_all
  have pr: "Reflected2.Fa (fst (Reflected2.gradient.flow 0 ?q t)) (snd (Reflected2.gradient.flow 0 ?q t)) < 0"
    "0 < Reflected2.Fb (fst (Reflected2.gradient.flow 0 ?q t)) (snd (Reflected2.gradient.flow 0 ?q t))"
    if "t \<le> 0" for t
    using right[OF that] unfolding A1 B1 match by simp_all
  note joined = wall_connection_field_sign[OF Pocket3_D10_Second_Wall.wall_crossing_orbit[OF p match] pl re pr, simplified, of t]
  show "0 < Chart2.Fa (fst (Chart2.gradient.flow 0 (Pocket3_D10_Second_Wall.crossing0 p) t))
                         (snd (Chart2.gradient.flow 0 (Pocket3_D10_Second_Wall.crossing0 p) t))" by (rule joined(1))
  show "0 < Chart2.Fb (fst (Chart2.gradient.flow 0 (Pocket3_D10_Second_Wall.crossing0 p) t))
                    (snd (Chart2.gradient.flow 0 (Pocket3_D10_Second_Wall.crossing0 p) t))" by (rule joined(2))
qed

end

context fixes p :: real
begin

interpretation Chart3: model "smul p Pocket3_D10_Third_Wall_Uniform.A" "Pocket3_D10_Third_Wall_Uniform.B" 0 .
interpretation Left3: model "smul p Pocket3_D10_Third_Wall_Uniform.A0" "Pocket3_D10_Third_Wall_Uniform.B0" 0 .
interpretation Right3: model "smul p Pocket3_D10_Third_Wall_Uniform.A1" "Pocket3_D10_Third_Wall_Uniform.B1" 0 .
interpretation Reflected3: model "wall_reverse_poly (smul p Pocket3_D10_Third_Wall_Uniform.A)" "wall_reverse_poly Pocket3_D10_Third_Wall_Uniform.B" 0 .

lemma wall3_chart_speed:
  assumes p: "p \<in> {Pocket3_D10_Third_Wall_Uniform.L..Pocket3_D10_Third_Wall_Uniform.R}"
    and match: "Pocket3_D10_Third_Wall.crossing0 p = Pocket3_D10_Third_Wall.crossing1 p"
  shows "0 < Chart3.Fa (fst (Chart3.gradient.flow 0 (Pocket3_D10_Third_Wall.crossing0 p) t))
                         (snd (Chart3.gradient.flow 0 (Pocket3_D10_Third_Wall.crossing0 p) t))"
    "0 < Chart3.Fb (fst (Chart3.gradient.flow 0 (Pocket3_D10_Third_Wall.crossing0 p) t))
                    (snd (Chart3.gradient.flow 0 (Pocket3_D10_Third_Wall.crossing0 p) t))"
proof -
  let ?q = "Pocket3_D10_Third_Wall.crossing0 p"
  note pp = Pocket3_D10_Third_Wall_Uniform.p_range[OF p]
  have K: "0 \<le> (524288::real)" and M: "0 \<le> (4::real)" by simp_all
  have s0: "(1::real) = 1 \<or> (1::real) = -1" and s1: "(-1::real) = 1 \<or> (-1::real) = -1" by simp_all
  note transport0 = wall_uniform_boxes_sound[OF pp Pocket3_D10_Third_Wall_Uniform.through_cells_0_4]
  note transport1 = wall_uniform_boxes_sound[OF pp Pocket3_D10_Third_Wall_Uniform.through_cells_1_8]
  note left = checked_shot_past_sign[OF pp(1) s0 K M Pocket3_D10_Third_Wall_Uniform.cone0(1) Pocket3_D10_Third_Wall_Uniform.launch_ok0
    Pocket3_D10_Third_Wall_Uniform.cone0(2) Pocket3_D10_Third_Wall_Uniform.bounds0 transport0 Pocket3_D10_Third_Wall.crossing_shot0[OF p]]
  note right = checked_shot_past_sign[OF pp(1) s1 K M Pocket3_D10_Third_Wall_Uniform.cone1(1) Pocket3_D10_Third_Wall_Uniform.launch_ok1
    Pocket3_D10_Third_Wall_Uniform.cone1(2) Pocket3_D10_Third_Wall_Uniform.bounds1 transport1 Pocket3_D10_Third_Wall.crossing_shot1[OF p]]
  have A0: "Pocket3_D10_Third_Wall_Uniform.A0 = Pocket3_D10_Third_Wall_Uniform.A" and B0: "Pocket3_D10_Third_Wall_Uniform.B0 = Pocket3_D10_Third_Wall_Uniform.B"
    by (simp_all add: Pocket3_D10_Third_Wall_Uniform.A0_def Pocket3_D10_Third_Wall_Uniform.B0_def smul_unit)
  have A1: "smul p Pocket3_D10_Third_Wall_Uniform.A1 = wall_reverse_poly (smul p Pocket3_D10_Third_Wall_Uniform.A)"
    and B1: "Pocket3_D10_Third_Wall_Uniform.B1 = wall_reverse_poly Pocket3_D10_Third_Wall_Uniform.B"
    by (simp_all add: Pocket3_D10_Third_Wall_Uniform.A1_def Pocket3_D10_Third_Wall_Uniform.B1_def pcomp_smul smul_smul_eq)
  have rs: "Reflected3.wall_shot_at (wall_physical_launch p Pocket3_D10_Third_Wall_Uniform.launch1)
      (wall_physical_rung p Pocket3_D10_Third_Wall_Uniform.section1) ?q"
    using Pocket3_D10_Third_Wall.crossing_shot1[OF p] unfolding A1 B1 match .
  have re: "{..0} \<subseteq> Reflected3.gradient.existence_ivl 0 ?q"
    using Reflected3.wall_shot_at_rebase[OF rs] by blast
  have pl: "0 < Chart3.Fa (fst (Chart3.gradient.flow 0 ?q t)) (snd (Chart3.gradient.flow 0 ?q t))"
    "0 < Chart3.Fb (fst (Chart3.gradient.flow 0 ?q t)) (snd (Chart3.gradient.flow 0 ?q t))"
    if "t \<le> 0" for t
    using left[OF that] unfolding A0 B0 by simp_all
  have pr: "Reflected3.Fa (fst (Reflected3.gradient.flow 0 ?q t)) (snd (Reflected3.gradient.flow 0 ?q t)) < 0"
    "0 < Reflected3.Fb (fst (Reflected3.gradient.flow 0 ?q t)) (snd (Reflected3.gradient.flow 0 ?q t))"
    if "t \<le> 0" for t
    using right[OF that] unfolding A1 B1 match by simp_all
  note joined = wall_connection_field_sign[OF Pocket3_D10_Third_Wall.wall_crossing_orbit[OF p match] pl re pr, simplified, of t]
  show "0 < Chart3.Fa (fst (Chart3.gradient.flow 0 (Pocket3_D10_Third_Wall.crossing0 p) t))
                         (snd (Chart3.gradient.flow 0 (Pocket3_D10_Third_Wall.crossing0 p) t))" by (rule joined(1))
  show "0 < Chart3.Fb (fst (Chart3.gradient.flow 0 (Pocket3_D10_Third_Wall.crossing0 p) t))
                    (snd (Chart3.gradient.flow 0 (Pocket3_D10_Third_Wall.crossing0 p) t))" by (rule joined(2))
qed

end

context
  fixes p j h c e :: real
begin

abbreviation chartA where
  "chartA \<equiv> wall_similarity_A j (e * h) h c (smul p A)"
abbreviation chartB where
  "chartB \<equiv> wall_similarity_B j (e * h) h c B"
interpretation Chart: model chartA chartB 0 .

lemma physical_monotone_reference:
  assumes p: "0 < p" and j: "0 < j" and h: "0 < h" and e: "e=1 \<or> e= -1"
    and conn: "Chart.wall_connecting_orbit W V q"
    and speed: "\<And>t. 0 < Chart.Fa (fst (Chart.gradient.flow 0 q t)) (snd (Chart.gradient.flow 0 q t))"
      "\<And>t. 0 < Chart.Fb (fst (Chart.gradient.flow 0 q t)) (snd (Chart.gradient.flow 0 q t))"
    and bounds:
      "fst (source_box i) < c+h * fst (wl_y W)"
      "c+h * snd (wl_y W) < snd (source_box i)"
      "fst (target_box i) < c-h * snd (wl_y V)"
      "c-h * fst (wl_y V) < snd (target_box i)"
  obtains z s t where "degree10_complete_pair i p z s t"
    "\<And>u. 0 < e * D.Fa p (fst (D.gradient.flow p 0 z u)) (snd (D.gradient.flow p 0 z u))"
    "\<And>u. 0 < D.Fb p (fst (D.gradient.flow p 0 z u)) (snd (D.gradient.flow p 0 z u))"
proof -
  have jpos: "0 < j*(e * h)^2" using j h e by auto
  have square: "h^2 = (e * h)^2" using e by auto
  let ?map = "\<lambda>w. (e * h * fst w,c+h * snd w)"
  from wall_similarity_connection[OF jpos square conn]
  obtain v s t where v: "v 0 = ?map q"
    "D.orbit_on p UNIV (\<lambda>r. fst (v r)) (\<lambda>r. snd (v r))"
    "(v \<longlongrightarrow> ?map s) at_bot" "(v \<longlongrightarrow> ?map t) at_top"
    "D.gradient_flow_field p (?map s) = 0" "D.gradient_flow_field p (?map t) = 0"
    "D.hessian_det p (fst (?map s)) (snd (?map s)) < 0"
    "D.hessian_det p (fst (?map t)) (snd (?map t)) < 0"
    and s: "Chart.wall_saddle_in_launch W s"
    and t: "model.wall_saddle_in_launch (wall_reverse_poly chartA) (wall_reverse_poly chartB)
        V (wall_reflect_point t)"
    unfolding comp_def by blast
  have sb: "fst (wl_y W) < snd s" "snd s < snd (wl_y W)"
    using s by (auto simp: Chart.wall_saddle_in_launch_def wall_saddle_at_def)
  have tb: "fst (wl_y V) < -snd t" "-snd t < snd (wl_y V)"
    using t by (auto simp: model.wall_saddle_in_launch_def wall_saddle_at_def wall_reflect_point_def)
  from mult_strict_left_mono[OF sb(1) h] mult_strict_left_mono[OF sb(2) h]
    mult_strict_left_mono[OF tb(1) h] mult_strict_left_mono[OF tb(2) h] bounds
  have boxes: "fst (source_box i) < snd (?map s)" "snd (?map s) < snd (source_box i)"
     "fst (target_box i) < snd (?map t)" "snd (?map t) < snd (target_box i)"
    by (simp only: snd_conv mult_minus_right; linarith)+
  let ?z = "?map q"
  from orbit_is_flow[OF v(2)] v(1) v(3-8) boxes p
  have pair: "degree10_complete_pair i p ?z (?map s) (?map t)"
    unfolding degree10_complete_pair_def by simp
  let ?inv = "inverse (j*(e * h)^2)"
  let ?f = "Chart.gradient.flow 0 q"
  let ?r = "\<lambda>u. ?map (?f (?inv * u))"
  have circ: "e * h*(j*(e * h)*F*?inv) = F" "h*(j * h * F*?inv) = F" for F
    using j h e by (auto simp: power2_eq_square field_simps)
  have cd: "((\<lambda>t. fst (?f t)) has_real_derivative Chart.Fa (fst (?f u)) (snd (?f u))) (at u)"
     "((\<lambda>t. snd (?f t)) has_real_derivative Chart.Fb (fst (?f u)) (snd (?f u))) (at u)" for u
    using conn by (auto simp: Chart.wall_connecting_orbit_def Chart.orbit_on_def Chart.Fa_def Chart.Fb_def)
  note field = wall_similarity_field[OF jpos square, where A="smul p A" and B=B and c=c, simplified]
  have pd: "((\<lambda>u. fst (?r u)) has_real_derivative D.Fa p (fst (?r t)) (snd (?r t))) (at t)"
     "((\<lambda>u. snd (?r u)) has_real_derivative D.Fb p (fst (?r t)) (snd (?r t))) (at t)" for t
  proof -
    have scale: "((\<lambda>t::real. ?inv * t) has_real_derivative ?inv) (at t)"
      by (auto intro!: derivative_eq_intros)
    note a = DERIV_cmult[OF DERIV_chain2[OF cd(1) scale], of "e * h"]
    note b = DERIV_add[OF DERIV_const[of c] DERIV_cmult[OF DERIV_chain2[OF cd(2) scale], of h]]
    show "((\<lambda>u. fst (?r u)) has_real_derivative D.Fa p (fst (?r t)) (snd (?r t))) (at t)"
      using a by (simp only: field circ fst_conv snd_conv)
    show "((\<lambda>u. snd (?r u)) has_real_derivative D.Fb p (fst (?r t)) (snd (?r t))) (at t)"
      using b by (simp only: field circ fst_conv snd_conv add_0)
  qed
  have orb: "D.orbit_on p UNIV (\<lambda>u. fst (?r u)) (\<lambda>u. snd (?r u))"
    using pd by (simp add: D.orbit_on_def D.Fa_def D.Fb_def)
  have z0: "?r 0 = ?z" by simp
  have z: "D.gradient.flow p 0 ?z = ?r" using orbit_is_flow(2)[OF orb] z0 by simp
  have jh: "0 < j * h" by (rule mult_pos_pos[OF j h])
  have a: "0 < e * D.Fa p (fst (D.gradient.flow p 0 ?z u)) (snd (D.gradient.flow p 0 ?z u))" for u
  proof -
    from speed(1)[of "?inv * u"] field(1)[of "fst (?f (?inv * u))" "snd (?f (?inv * u))"]
    have "0 < (j * h) * (e * D.Fa p (fst (?r u)) (snd (?r u)))" by (simp add: mult_ac)
    from zero_less_mult_pos[OF this jh] show ?thesis by (simp only: z)
  qed
  have b: "0 < D.Fb p (fst (D.gradient.flow p 0 ?z u)) (snd (D.gradient.flow p 0 ?z u))" for u
  proof -
    from speed(2)[of "?inv * u"] field(2)[of "fst (?f (?inv * u))" "snd (?f (?inv * u))"]
    have "0 < (j * h) * D.Fb p (fst (?r u)) (snd (?r u))" by (simp add: mult.assoc)
    from zero_less_mult_pos[OF this jh] show ?thesis by (simp only: z)
  qed
  show thesis by (rule that[OF pair a b])
qed

end

lemma wall1_physical_reference:
  assumes narrow: "scale1 * Pocket3_D10_Wall.lower < Lambda" "Lambda < scale1 * Pocket3_D10_Wall.upper"
    and gap: "Pocket3_D10_Original_Wall.signed_gap Lambda = 0"
  obtains z s t where "degree10_complete_pair Wall1 Lambda z s t"
    "\<And>u. 0 < (-1::real) * D.Fa Lambda (fst (D.gradient.flow Lambda 0 z u)) (snd (D.gradient.flow Lambda 0 z u))"
    "\<And>u. 0 < D.Fb Lambda (fst (D.gradient.flow Lambda 0 z u)) (snd (D.gradient.flow Lambda 0 z u))"
proof -
  let ?h = "Pocket3_D10_Original_Wall.h"
  let ?k = "Pocket3_D10_Original_Wall.k"
  let ?c = "Pocket3_D10_Original_Wall.section_b"
  let ?j = "?k / (?h * Pocket3_D10_Original_Wall.ell)"
  let ?e = "(-1::real)"
  let ?p = "?h / ?k * Lambda"
  let ?w = "wall_physical_launch ?p Pocket3_D10_Wall_Uniform.launch0"
  let ?v = "wall_physical_launch ?p Pocket3_D10_Wall_Uniform.launch1"
  let ?q = "Pocket3_D10_Wall.crossing0 ?p"
  have h: "0 < ?h" and k: "0 < ?k" and j: "0 < ?j"
    using Pocket3_D10_Original_Wall.h_pos Pocket3_D10_Original_Wall.k_pos Pocket3_D10_Original_Wall.ell_pos by simp_all
  have e: "?e=1 \<or> ?e= -1" by simp
  have ratio: "0 < ?h/?k" using h k by simp
  have iscale: "?h/?k * (scale1 * x) = x" "scale1 * (?h/?k * x) = x" for x
    using h k by (simp_all add: field_simps)
  from mult_strict_left_mono[OF narrow(1) ratio] mult_strict_left_mono[OF narrow(2) ratio]
  have np: "Pocket3_D10_Wall.lower < ?p" "?p < Pocket3_D10_Wall.upper" by (simp_all only: iscale)
  have wide: "?p \<in> {Pocket3_D10_Wall_Uniform.L..Pocket3_D10_Wall_Uniform.R}" using Pocket3_D10_Wall.bracket_order np by auto
  have floor: "0 < scale1 * Pocket3_D10_Wall.lower"
      unfolding Pocket3_D10_Original_Wall.h_def Pocket3_D10_Original_Wall.k_def Pocket3_D10_Wall.lower_def by eval
  have Lambda: "0 < Lambda" by (rule less_trans[OF floor narrow(1)])
  have match: "Pocket3_D10_Wall.crossing0 ?p = Pocket3_D10_Wall.crossing1 ?p"
    using Pocket3_D10_Wall.wall_crossings_agree[OF wide] gap k unfolding Pocket3_D10_Original_Wall.signed_gap_def by auto
  have coeff: "wall_similarity_A ?j (?e * ?h) ?h ?c (smul Lambda A) = smul ?p Pocket3_D10_Wall_Uniform.A"
    "wall_similarity_B ?j (?e * ?h) ?h ?c B = Pocket3_D10_Wall_Uniform.B"
    using Pocket3_D10_Original_Wall.similarity_coefficients(1)[of ?p] Pocket3_D10_Original_Wall.similarity_coefficients(2) unfolding iscale original_coefficients by simp_all
  have con: "model.wall_connecting_orbit (wall_similarity_A ?j (?e * ?h) ?h ?c (smul Lambda A))
    (wall_similarity_B ?j (?e * ?h) ?h ?c B) ?w ?v ?q"
    using Pocket3_D10_Wall.wall_crossing_orbit[OF wide match] unfolding coeff .
  note speed = wall1_chart_speed[OF wide match, folded coeff]
  have cut:
      "fst (source_box Wall1) < ?c+?h * fst (wl_y ?w)"
      "?c+?h * snd (wl_y ?w) < snd (source_box Wall1)"
      "fst (target_box Wall1) < ?c-?h * snd (wl_y ?v)"
      "?c-?h * fst (wl_y ?v) < snd (target_box Wall1)"
    unfolding wall_physical_launch_fields(1) Pocket3_D10_Original_Wall.section_b_def Pocket3_D10_Original_Wall.h_def Pocket3_D10_Wall_Uniform.launch0_def Pocket3_D10_Wall_Uniform.launch1_def by eval+
  show thesis by (rule physical_monotone_reference[OF Lambda j h e con speed cut]) (rule that)
qed

lemma wall2_physical_reference:
  assumes narrow: "scale2 * Pocket3_D10_Second_Wall.lower < Lambda" "Lambda < scale2 * Pocket3_D10_Second_Wall.upper"
    and gap: "Pocket3_D10_Second_Original_Wall.signed_gap Lambda = 0"
  obtains z s t where "degree10_complete_pair Wall2 Lambda z s t"
    "\<And>u. 0 < (1::real) * D.Fa Lambda (fst (D.gradient.flow Lambda 0 z u)) (snd (D.gradient.flow Lambda 0 z u))"
    "\<And>u. 0 < D.Fb Lambda (fst (D.gradient.flow Lambda 0 z u)) (snd (D.gradient.flow Lambda 0 z u))"
proof -
  let ?h = "Pocket3_D10_Second_Original_Wall.h"
  let ?k = "Pocket3_D10_Second_Original_Wall.k"
  let ?c = "Pocket3_D10_Second_Original_Wall.section_b"
  let ?j = "?k / (?h * Pocket3_D10_Second_Original_Wall.ell)"
  let ?e = "(1::real)"
  let ?p = "?h / ?k * Lambda"
  let ?w = "wall_physical_launch ?p Pocket3_D10_Second_Wall_Uniform.launch0"
  let ?v = "wall_physical_launch ?p Pocket3_D10_Second_Wall_Uniform.launch1"
  let ?q = "Pocket3_D10_Second_Wall.crossing0 ?p"
  have h: "0 < ?h" and k: "0 < ?k" and j: "0 < ?j"
    using Pocket3_D10_Second_Original_Wall.h_pos Pocket3_D10_Second_Original_Wall.k_pos Pocket3_D10_Second_Original_Wall.ell_pos by simp_all
  have e: "?e=1 \<or> ?e= -1" by simp
  have ratio: "0 < ?h/?k" using h k by simp
  have iscale: "?h/?k * (scale2 * x) = x" "scale2 * (?h/?k * x) = x" for x
    using h k by (simp_all add: field_simps)
  from mult_strict_left_mono[OF narrow(1) ratio] mult_strict_left_mono[OF narrow(2) ratio]
  have np: "Pocket3_D10_Second_Wall.lower < ?p" "?p < Pocket3_D10_Second_Wall.upper" by (simp_all only: iscale)
  have wide: "?p \<in> {Pocket3_D10_Second_Wall_Uniform.L..Pocket3_D10_Second_Wall_Uniform.R}" using Pocket3_D10_Second_Wall.bracket_order np by auto
  have floor: "0 < scale2 * Pocket3_D10_Second_Wall.lower"
      unfolding Pocket3_D10_Second_Original_Wall.h_def Pocket3_D10_Second_Original_Wall.k_def Pocket3_D10_Second_Wall.lower_def by eval
  have Lambda: "0 < Lambda" by (rule less_trans[OF floor narrow(1)])
  have match: "Pocket3_D10_Second_Wall.crossing0 ?p = Pocket3_D10_Second_Wall.crossing1 ?p"
    using Pocket3_D10_Second_Wall.wall_crossings_agree[OF wide] gap k unfolding Pocket3_D10_Second_Original_Wall.signed_gap_def by auto
  have coeff: "wall_similarity_A ?j (?e * ?h) ?h ?c (smul Lambda A) = smul ?p Pocket3_D10_Second_Wall_Uniform.A"
    "wall_similarity_B ?j (?e * ?h) ?h ?c B = Pocket3_D10_Second_Wall_Uniform.B"
    using Pocket3_D10_Second_Original_Wall.similarity_coefficients(1)[of ?p] Pocket3_D10_Second_Original_Wall.similarity_coefficients(2) unfolding iscale original_coefficients by simp_all
  have con: "model.wall_connecting_orbit (wall_similarity_A ?j (?e * ?h) ?h ?c (smul Lambda A))
    (wall_similarity_B ?j (?e * ?h) ?h ?c B) ?w ?v ?q"
    using Pocket3_D10_Second_Wall.wall_crossing_orbit[OF wide match] unfolding coeff .
  note speed = wall2_chart_speed[OF wide match, folded coeff]
  have cut:
      "fst (source_box Wall2) < ?c+?h * fst (wl_y ?w)"
      "?c+?h * snd (wl_y ?w) < snd (source_box Wall2)"
      "fst (target_box Wall2) < ?c-?h * snd (wl_y ?v)"
      "?c-?h * fst (wl_y ?v) < snd (target_box Wall2)"
    unfolding wall_physical_launch_fields(1) Pocket3_D10_Second_Original_Wall.section_b_def Pocket3_D10_Second_Original_Wall.h_def Pocket3_D10_Second_Wall_Uniform.launch0_def Pocket3_D10_Second_Wall_Uniform.launch1_def by eval+
  show thesis by (rule physical_monotone_reference[OF Lambda j h e con speed cut]) (rule that)
qed

lemma wall3_physical_reference:
  assumes narrow: "scale3 * Pocket3_D10_Third_Wall.lower < Lambda" "Lambda < scale3 * Pocket3_D10_Third_Wall.upper"
    and gap: "Pocket3_D10_Third_Original_Wall.signed_gap Lambda = 0"
  obtains z s t where "degree10_complete_pair Wall3 Lambda z s t"
    "\<And>u. 0 < (-1::real) * D.Fa Lambda (fst (D.gradient.flow Lambda 0 z u)) (snd (D.gradient.flow Lambda 0 z u))"
    "\<And>u. 0 < D.Fb Lambda (fst (D.gradient.flow Lambda 0 z u)) (snd (D.gradient.flow Lambda 0 z u))"
proof -
  let ?h = "Pocket3_D10_Third_Original_Wall.h"
  let ?k = "Pocket3_D10_Third_Original_Wall.k"
  let ?c = "Pocket3_D10_Third_Original_Wall.section_b"
  let ?j = "?k / (?h * Pocket3_D10_Third_Original_Wall.ell)"
  let ?e = "(-1::real)"
  let ?p = "?h / ?k * Lambda"
  let ?w = "wall_physical_launch ?p Pocket3_D10_Third_Wall_Uniform.launch0"
  let ?v = "wall_physical_launch ?p Pocket3_D10_Third_Wall_Uniform.launch1"
  let ?q = "Pocket3_D10_Third_Wall.crossing0 ?p"
  have h: "0 < ?h" and k: "0 < ?k" and j: "0 < ?j"
    using Pocket3_D10_Third_Original_Wall.h_pos Pocket3_D10_Third_Original_Wall.k_pos Pocket3_D10_Third_Original_Wall.ell_pos by simp_all
  have e: "?e=1 \<or> ?e= -1" by simp
  have ratio: "0 < ?h/?k" using h k by simp
  have iscale: "?h/?k * (scale3 * x) = x" "scale3 * (?h/?k * x) = x" for x
    using h k by (simp_all add: field_simps)
  from mult_strict_left_mono[OF narrow(1) ratio] mult_strict_left_mono[OF narrow(2) ratio]
  have np: "Pocket3_D10_Third_Wall.lower < ?p" "?p < Pocket3_D10_Third_Wall.upper" by (simp_all only: iscale)
  have wide: "?p \<in> {Pocket3_D10_Third_Wall_Uniform.L..Pocket3_D10_Third_Wall_Uniform.R}" using Pocket3_D10_Third_Wall.bracket_order np by auto
  have floor: "0 < scale3 * Pocket3_D10_Third_Wall.lower"
      unfolding Pocket3_D10_Third_Original_Wall.h_def Pocket3_D10_Third_Original_Wall.k_def Pocket3_D10_Third_Wall.lower_def by eval
  have Lambda: "0 < Lambda" by (rule less_trans[OF floor narrow(1)])
  have match: "Pocket3_D10_Third_Wall.crossing0 ?p = Pocket3_D10_Third_Wall.crossing1 ?p"
    using Pocket3_D10_Third_Wall.wall_crossings_agree[OF wide] gap k unfolding Pocket3_D10_Third_Original_Wall.signed_gap_def by auto
  have coeff: "wall_similarity_A ?j (?e * ?h) ?h ?c (smul Lambda A) = smul ?p Pocket3_D10_Third_Wall_Uniform.A"
    "wall_similarity_B ?j (?e * ?h) ?h ?c B = Pocket3_D10_Third_Wall_Uniform.B"
    using Pocket3_D10_Third_Original_Wall.similarity_coefficients(1)[of ?p] Pocket3_D10_Third_Original_Wall.similarity_coefficients(2) unfolding iscale original_coefficients by simp_all
  have con: "model.wall_connecting_orbit (wall_similarity_A ?j (?e * ?h) ?h ?c (smul Lambda A))
    (wall_similarity_B ?j (?e * ?h) ?h ?c B) ?w ?v ?q"
    using Pocket3_D10_Third_Wall.wall_crossing_orbit[OF wide match] unfolding coeff .
  note speed = wall3_chart_speed[OF wide match, folded coeff]
  have cut:
      "fst (source_box Wall3) < ?c+?h * fst (wl_y ?w)"
      "?c+?h * snd (wl_y ?w) < snd (source_box Wall3)"
      "fst (target_box Wall3) < ?c-?h * snd (wl_y ?v)"
      "?c-?h * fst (wl_y ?v) < snd (target_box Wall3)"
    unfolding wall_physical_launch_fields(1) Pocket3_D10_Third_Original_Wall.section_b_def Pocket3_D10_Third_Original_Wall.h_def Pocket3_D10_Third_Wall_Uniform.launch0_def Pocket3_D10_Third_Wall_Uniform.launch1_def by eval+
  show thesis by (rule physical_monotone_reference[OF Lambda j h e con speed cut]) (rule that)
qed

end
