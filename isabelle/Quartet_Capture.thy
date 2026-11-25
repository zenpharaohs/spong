theory Quartet_Capture
  imports Continuation Morse_Example
begin

interpretation quartet: model quartet_A quartet_B quartet_C .

abbreviation "quartet_minimum z \<equiv>
  (184/100 < snd z \<and> snd z < 185/100 \<and>
    quartet.Fa (fst z) (snd z) = 0 \<and> quartet.Fb (fst z) (snd z) = 0)"

definition quartet_destination :: "real \<times> real" where
  "quartet_destination = (THE z. quartet_minimum z)"

lemma quartet_minimum_unique: "\<exists>!z. quartet_minimum z"
  using quartet_unique_critical[of "184/100" "185/100" True] by simp

lemma quartet_destination_correct: "quartet_minimum quartet_destination"
  unfolding quartet_destination_def by (rule theI'[OF quartet_minimum_unique])

lemma quartet_capture_unique:
  assumes "quartet.box_margin 0 90 (3/2) (11/5) x y \<le> 0"
    "quartet.Fa x y = 0" "quartet.Fb x y = 0"
  shows "(x,y) = quartet_destination"
proof -
  have bounds: "3/2 \<le> y" "y \<le> 11/5" using assms(1)
    by (simp_all add: quartet.box_margin_nonpos)
  have "\<exists>(s,t,up)\<in>set [(-63/100,-62/100,False),(31/100,32/100,True),
      (63/100,64/100,False),(184/100,185/100,True)]. s < y \<and> y < t"
    using quartet_inventory(2)[of x y] assms(2,3) by blast
  then have "184/100 < y \<and> y < 185/100" using bounds by (auto; linarith)
  then have "quartet_minimum (x,y)" using assms(2,3) by simp
  then show ?thesis unfolding quartet_destination_def by (rule the1_equality[OF quartet_minimum_unique, symmetric])
qed

lemma quartet_positive_A: "0 < pev quartet_A b"
  using quartet_inventory(1) .

definition quartet_floor_poly where
  "quartet_floor_poly = psub (smul quartet_C quartet_A) (pmul quartet_B quartet_B)"

lemma quartet_floor_checks:
  "ray_pos quartet_floor_poly (-4) (-1)"
  "pos_on 12 quartet_floor_poly (-4) 4"
  "ray_pos quartet_floor_poly 4 1"
  by eval+

lemma quartet_loss_nonnegative: "0 \<le> quartet.L a b"
proof -
  have "0 < pev quartet_floor_poly b"
  proof (cases "b < -4")
    case True
    then show ?thesis using ray_pos_sound[OF quartet_floor_checks(1), of "-4-b"] by simp
  next
    case False
    show ?thesis
    proof (cases "b > 4")
      case True
      then show ?thesis using ray_pos_sound[OF quartet_floor_checks(3), of "b-4"] by simp
    next
      case False
      with \<open>\<not> b < -4\<close> show ?thesis by (intro pos_on_sound[OF quartet_floor_checks(2)]) simp_all
    qed
  qed
  then show ?thesis by (intro quartet.loss_bound_from_backbone[OF quartet_positive_A])
    (simp add: quartet_floor_poly_def less_imp_le)
qed

lemma quartet_wall_levels:
  "200 < quartet_C"
  "0 < (quartet_C - 200) * pev quartet_A (3/2) - (pev quartet_B (3/2))^2"
  "0 < (quartet_C - 200) * pev quartet_A (11/5) - (pev quartet_B (11/5))^2"
  "pos_on 12 (psub (lev_p quartet_C quartet_A quartet_B [90] [0,1]) [200]) (3/2) (11/5)"
  by eval+

lemma quartet_wall:
  assumes wall: "quartet.box_margin 0 90 (3/2) (11/5) x y = 0"
  shows "200 \<le> quartet.L x y"
proof -
  have bounds: "3/2 \<le> y" "y \<le> 11/5"
    using quartet.box_margin_nonpos[of 0 90 "3/2" "11/5" x y] wall by simp_all
  have edge: "x = 0 \<or> x = 90 \<or> y = 3/2 \<or> y = 11/5"
    using wall unfolding quartet.box_margin_def by (auto simp: max_def split: if_splits; linarith)
  have yedge: "200 < quartet.L x y" if "y = 3/2 \<or> y = 11/5"
  proof -
    have pos: "0 < pev quartet_A y" by (rule quartet_positive_A)
    have prod: "0 < (quartet_C - 200) * pev quartet_A y - (pev quartet_B y)^2"
      using that quartet_wall_levels(2,3) by blast
    have low: "200 < quartet_C - (pev quartet_B y)^2 / pev quartet_A y"
      using prod pos by (simp add: field_simps algebra_simps)
    have "0 \<le> pev quartet_A y * (x - quartet.a_star y)^2" using pos by simp
    then show ?thesis using quartet.backbone_loss[of y x] pos low by linarith
  qed
  have "200 < quartet.L 90 y"
    using pos_on_sound[OF quartet_wall_levels(4) bounds] by simp
  with edge yedge quartet_wall_levels(1) show ?thesis by (auto simp: quartet.L_def)
qed

theorem quartet_captured:
  assumes "quartet.orbit_on {t0..} a b"
    "quartet.box_margin 0 90 (3/2) (11/5) (a t0) (b t0) < 0"
    "quartet.L (a t0) (b t0) < 200"
  shows "((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_destination) at_top"
  by (rule quartet.sublevel_box_capture[OF assms quartet_wall quartet_capture_unique])

end
