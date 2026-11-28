theory Residual_Connection
  imports Spong_Residual.Residual_Scaled Spong_ODE.Gradient_Flow Spong_Uphill.Morse
begin

record residual_connection =
  rc_A :: "real list"
  rc_B :: "real list"
  rc_C :: real
  rc_left :: "real \<times> real"
  rc_right :: "real \<times> real"
  rc_first :: gcell
  rc_b0 :: real
  rc_b1 :: real
  rc_p :: "real list"
  rc_entry :: real
  rc_exit :: real
  rc_slices :: "residual_slice list"
  rc_scales :: residual_scales
  rc_inventory_lo :: real
  rc_inventory :: "morse_cell list"
  rc_min_lo :: real
  rc_min_hi :: real
  rc_al :: real
  rc_ah :: real
  rc_bl :: real
  rc_bh :: real
  rc_level :: real

abbreviation "rc_inventory_hi W \<equiv> inventory_end (rc_inventory_lo W) (rc_inventory W)"
abbreviation "rc_intervals W \<equiv> root_intervals (rc_inventory_lo W) (rc_inventory W)"
abbreviation "rc_min W \<equiv> (rc_min_lo W,rc_min_hi W,True)"
abbreviation "rc_floor W \<equiv> psub (smul (rc_C W+1) (rc_A W)) (pmul (rc_B W) (rc_B W))"
abbreviation "rc_out_lo W \<equiv> pev (rc_p W) 1-rc_exit W"
abbreviation "rc_out_hi W \<equiv> pev (rc_p W) 1+rc_exit W"

definition rc_inventory_ok where
  "rc_inventory_ok W \<longleftrightarrow>
    inventory_ok 12 (rc_A W) (rc_B W) (rc_inventory_lo W) (rc_inventory W) \<and>
    rc_min W \<in> set (rc_intervals W) \<and>
    (\<forall>(l,u,m)\<in>set (rc_intervals W). (l,u,m) = rc_min W \<or> u \<le> rc_bl W \<or> rc_bh W \<le> l)"

definition rc_floor_ok where
  "rc_floor_ok W \<longleftrightarrow> ray_pos (rc_floor W) (rc_inventory_lo W) (-1) \<and>
    pos_on 12 (rc_floor W) (rc_inventory_lo W) (rc_inventory_hi W) \<and>
    ray_pos (rc_floor W) (rc_inventory_hi W) 1"

definition rc_wall_ok where
  "rc_wall_ok W \<longleftrightarrow>
    0 < (rc_C W-rc_level W)*pev (rc_A W) (rc_bl W)-(pev (rc_B W) (rc_bl W))^2 \<and>
    0 < (rc_C W-rc_level W)*pev (rc_A W) (rc_bh W)-(pev (rc_B W) (rc_bh W))^2 \<and>
    pos_on 12 (psub (lev_p (rc_C W) (rc_A W) (rc_B W) [rc_al W] [0,1]) [rc_level W]) (rc_bl W) (rc_bh W) \<and>
    pos_on 12 (psub (lev_p (rc_C W) (rc_A W) (rc_B W) [rc_ah W] [0,1]) [rc_level W]) (rc_bl W) (rc_bh W)"

abbreviation "rc_sign W \<equiv> gsg (rc_first W)"
abbreviation "rc_chain W \<equiv> [(rc_first W,
  min (gx0 (rc_first W)) (rc_b0 W), max (gx0 (rc_first W)) (rc_b0 W))]"

definition rc_first_ok where
  "rc_first_ok W \<longleftrightarrow>
    (let G=rc_first W; L=rc_left W; R=rc_right W in
     gedge 10 G (fst L) (snd L) (fst R) (snd R) \<and>
     gchain_free 10 (rc_A W) (rc_B W) (rc_chain W) \<and>
     gcell_ok 10 (rc_A W) (rc_B W) G \<and> gxb G \<and> (gsg G = 1 \<or> gsg G = -1) \<and>
     gx0 G+gw G = rc_b0 W \<and> gw G \<noteq> 0 \<and> gsg G * snd L \<le> gsg G * rc_b0 W \<and> gsg G * snd R \<le> gsg G * rc_b0 W \<and>
     pev (rc_p W) 0-rc_entry W \<le> pev (glo G) 1 \<and> pev (gup G) 1 \<le> pev (rc_p W) 0+rc_entry W)"

definition rc_patch_ok where
  "rc_patch_ok W \<longleftrightarrow> check_scaled_residual_patch (rc_A W) (rc_B W) (rc_b0 W)
    (rc_b1 W-rc_b0 W) (rc_p W) (rc_scales W) 0 (rc_entry W) (rc_exit W) (rc_slices W)"

definition rc_exit_ok where
  "rc_exit_ok W \<longleftrightarrow>
    rc_al W < rc_out_lo W \<and> rc_out_hi W < rc_ah W \<and> rc_out_lo W < rc_out_hi W \<and>
    rc_bl W < rc_b1 W \<and> rc_b1 W < rc_bh W \<and>
    pos01 2 (psub [rc_level W] (lev_p (rc_C W) (rc_A W) (rc_B W)
       [rc_out_lo W,rc_out_hi W-rc_out_lo W] [rc_b1 W]))"

definition residual_connection_ok where
  "residual_connection_ok W \<longleftrightarrow>
    rc_b0 W \<noteq> rc_b1 W \<and> rc_inventory_ok W \<and> rc_floor_ok W \<and>
    rc_wall_ok W \<and> rc_first_ok W \<and> rc_exit_ok W \<and> rc_patch_ok W"

definition rc_rung where
  "rc_rung W r =
    (fst (rc_left W)+r*(fst (rc_right W)-fst (rc_left W)),
     snd (rc_left W)+r*(snd (rc_right W)-snd (rc_left W)))"

definition rc_destination where
  "rc_destination W = (THE z. rc_min_lo W < snd z \<and> snd z < rc_min_hi W \<and>
    model.gradient_flow_field (rc_A W) (rc_B W) z = 0)"

locale checked_residual_connection =
  b_residual "rc_A W" "rc_B W" "rc_C W" "rc_b0 W" "rc_b1 W-rc_b0 W" "rc_p W"
  for W :: residual_connection +
  assumes checked: "residual_connection_ok W"
begin

lemma inventory_check: "inventory_ok 12 (rc_A W) (rc_B W) (rc_inventory_lo W) (rc_inventory W)"
  using checked by (simp add: residual_connection_ok_def rc_inventory_ok_def)

lemmas inventory = critical_inventory[OF inventory_check]

lemma minimum_member: "rc_min W \<in> set (rc_intervals W)"
  using checked by (simp add: residual_connection_ok_def rc_inventory_ok_def)

abbreviation "landing z \<equiv>
  rc_min_lo W < snd z \<and> snd z < rc_min_hi W \<and>
  Fa (fst z) (snd z) = 0 \<and> Fb (fst z) (snd z) = 0"

lemma minimum_unique: "\<exists>!z. landing z" by (rule inventory_unique_critical[OF inventory_check minimum_member])

lemma destination_is_minimum:
  "landing (rc_destination W)"
proof -
  have predicate: "(\<lambda>z. rc_min_lo W < snd z \<and> snd z < rc_min_hi W \<and>
      model.gradient_flow_field (rc_A W) (rc_B W) z = 0) = (\<lambda>z. landing z)"
    by (intro ext) (simp add: gradient_flow_field_def zero_prod_def)
  show ?thesis unfolding rc_destination_def predicate by (rule theI'[OF minimum_unique])
qed

lemma destination_positive_hessian:
  assumes "v \<noteq> 0 \<or> w \<noteq> 0"
  shows "0 < hessian_form (fst (rc_destination W)) (snd (rc_destination W)) v w"
  using inventory_hessian_type[OF inventory_check minimum_member] destination_is_minimum assms by auto

lemma capture_unique:
  assumes "box_margin (rc_al W) (rc_ah W) (rc_bl W) (rc_bh W) x y \<le> 0"
    "Fa x y = 0" "Fb x y = 0"
  shows "(x,y) = rc_destination W"
proof -
  have bounds: "rc_bl W \<le> y" "y \<le> rc_bh W" using assms(1) by (simp_all add: box_margin_nonpos)
  obtain l u up where m: "(l,u,up) \<in> set (rc_intervals W)" "l < y" "y < u"
    using inventory(2)[of x y] assms(2,3) by blast
  have "(l,u,up) = rc_min W \<or> u \<le> rc_bl W \<or> rc_bh W \<le> l"
    using checked m(1) unfolding residual_connection_ok_def rc_inventory_ok_def by fastforce
  then have "landing (x,y)" using bounds m(2,3) assms(2,3) by auto
  then show ?thesis using destination_is_minimum minimum_unique by blast
qed

lemma floor_checks:
  "ray_pos (rc_floor W) (rc_inventory_lo W) (-1)"
  "pos_on 12 (rc_floor W) (rc_inventory_lo W) (rc_inventory_hi W)"
  "ray_pos (rc_floor W) (rc_inventory_hi W) 1"
  using checked by (simp_all add: residual_connection_ok_def rc_floor_ok_def)

lemma loss_floor: "-1 \<le> L a b"
proof -
  have "0 < pev (rc_floor W) b"
  proof (cases "b < (rc_inventory_lo W)")
    case True
    then show ?thesis using ray_pos_sound[OF floor_checks(1), of "(rc_inventory_lo W)-b"] by simp
  next
    case False
    show ?thesis
    proof (cases "b > rc_inventory_hi W")
      case True
      then show ?thesis using ray_pos_sound[OF floor_checks(3), of "b-rc_inventory_hi W"] by simp
    next
      case False
      with \<open>\<not> b < (rc_inventory_lo W)\<close> show ?thesis by (intro pos_on_sound[OF floor_checks(2)]) simp_all
    qed
  qed
  then show ?thesis by (intro loss_bound_from_backbone[OF inventory(1)])
    (simp add: less_imp_le)
qed

lemma wall_checks:
  "0 < ((rc_C W)-(rc_level W)) * pev (rc_A W) (rc_bl W) - (pev (rc_B W) (rc_bl W))^2"
  "0 < ((rc_C W)-(rc_level W)) * pev (rc_A W) (rc_bh W) - (pev (rc_B W) (rc_bh W))^2"
  "pos_on 12 (psub (lev_p (rc_C W) (rc_A W) (rc_B W) [rc_al W] [0,1]) [(rc_level W)]) (rc_bl W) (rc_bh W)"
  "pos_on 12 (psub (lev_p (rc_C W) (rc_A W) (rc_B W) [rc_ah W] [0,1]) [(rc_level W)]) (rc_bl W) (rc_bh W)"
  using checked by (simp_all add: residual_connection_ok_def rc_wall_ok_def)

lemma wall:
  assumes wall: "box_margin (rc_al W) (rc_ah W) (rc_bl W) (rc_bh W) x y = 0"
  shows "(rc_level W) \<le> L x y"
proof -
  have bounds: "rc_bl W \<le> y" "y \<le> (rc_bh W)" using wall box_margin_nonpos[of "rc_al W" "rc_ah W" "rc_bl W" "rc_bh W" x y] by auto
  have edge: "x = rc_al W \<or> x = rc_ah W \<or> y = (rc_bl W) \<or> y = (rc_bh W)"
    using wall unfolding box_margin_def by (auto simp: max_def split: if_splits; linarith)
  have yedge: "(rc_level W) < L x y" if "y = (rc_bl W) \<or> y = (rc_bh W)"
  proof -
    have pos: "0 < pev (rc_A W) y" by (rule inventory(1))
    have prod: "0 < ((rc_C W) - (rc_level W)) * pev (rc_A W) y - (pev (rc_B W) y)^2"
      using that wall_checks(1,2) by blast
    have low: "(rc_level W) < (rc_C W) - (pev (rc_B W) y)^2 / pev (rc_A W) y"
      using prod pos by (simp add: field_simps algebra_simps)
    have "0 \<le> pev (rc_A W) y * (x - a_star y)^2" using pos by simp
    then show ?thesis using backbone_loss[OF less_imp_neq[OF pos, symmetric], of x] low by linarith
  qed
  have "(rc_level W) < L (rc_al W) y" "(rc_level W) < L (rc_ah W) y"
    using pos_on_sound[OF wall_checks(3) bounds] pos_on_sound[OF wall_checks(4) bounds]
    by (simp_all add: L_def)
  with edge yedge show ?thesis by (blast intro: less_imp_le)
qed

lemma first_checks:
  "gedge 10 (rc_first W) (fst (rc_left W)) (snd (rc_left W)) (fst (rc_right W)) (snd (rc_right W))"
  "gchain_free 10 (rc_A W) (rc_B W) (rc_chain W)"
  "gcell_ok 10 (rc_A W) (rc_B W) (rc_first W)"
  "gxb (rc_first W)" "rc_sign W = 1 \<or> rc_sign W = -1"
  "gx0 (rc_first W) + gw (rc_first W) = (rc_b0 W)" "gw (rc_first W) \<noteq> 0"
  "rc_sign W * snd (rc_left W) \<le> rc_sign W * rc_b0 W"
  "rc_sign W * snd (rc_right W) \<le> rc_sign W * rc_b0 W"
  "pev (rc_p W) 0 - (rc_entry W) \<le> pev (glo (rc_first W)) 1"
  "pev (gup (rc_first W)) 1 \<le> pev (rc_p W) 0 + (rc_entry W)"
  using checked by (simp_all add: residual_connection_ok_def rc_first_ok_def Let_def)

lemma reach_patch:
  assumes orb: "orbit_on {t0..} a b" and r: "0 \<le> r" "r \<le> 1"
    and start: "(a t0,b t0) = rc_rung W r"
  obtains T where "t0 \<le> T" "b T = (rc_b0 W)" "\<bar>a T-pev (rc_p W) 0\<bar> \<le> (rc_entry W)"
proof -
  have on: "a t0 = fst (rc_left W) + r*(fst (rc_right W)-fst (rc_left W))"
    "b t0 = snd (rc_left W) + r*(snd (rc_right W)-snd (rc_left W))"
    using start by (simp_all add: rc_rung_def)
  let ?sg = "rc_sign W"
  let ?coord = "\<lambda>t. ?sg * b t"
  have sg: "?sg \<noteq> 0" using first_checks(5) by auto
  have edge: "gedge 10 (fst (hd (rc_chain W)))
      (fst (rc_left W)) (snd (rc_left W)) (fst (rc_right W)) (snd (rc_right W))"
    using first_checks(1) by simp
  obtain U where U: "t0 \<le> U" "?sg * rc_b0 W < ?coord U"
    using gedge_reach[OF first_checks(2) edge orb r on] first_checks(4,6)
    by (simp add: gcx_def) blast
  have "(1-r) * (?sg * snd (rc_left W)) + r * (?sg * snd (rc_right W)) \<le> ?sg * rc_b0 W"
    by (rule convex_bound_le[OF first_checks(8,9)]) (use r in auto)
  then have entry_b: "?coord t0 \<le> ?sg * rc_b0 W" by (simp add: on algebra_simps)
  have cont: "isCont ?coord t" if "t0 \<le> t" "t \<le> U" for t
    by (intro continuous_intros orbit_continuous[OF orb]) (use that in auto)
  obtain T where T: "t0 \<le> T" "?coord T = ?sg * rc_b0 W"
    and upto: "\<And>t. t0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> ?coord t \<le> ?sg * rc_b0 W"
    using first_hit[OF cont U(1) entry_b less_imp_le[OF U(2)]] by blast
  have bend: "b T = rc_b0 W" using T(2) sg by simp
  have st: "gstate (rc_first W) (a t0) (b t0)"
    using gedge_sound[OF first_checks(1) r] by (simp only: on)
  have upto_orbit: "orbit_on {t0..T} a b" by (rule orbit_on_subset[OF orb]) auto
  have "gstate (rc_first W) (a T) (b T)"
    by (rule gcell_sound[OF first_checks(3) upto_orbit st _ T(1) order_refl])
      (simp add: gcx_def first_checks(4-6) upto)
  then obtain s where s: "b T = gx0 (rc_first W) + gw (rc_first W)* s"
    "pev (glo (rc_first W)) s \<le> a T" "a T \<le> pev (gup (rc_first W)) s"
    by (auto simp: gstate_def gcx_def gcy_def first_checks(4))
  have "gw (rc_first W) * s = gw (rc_first W)*1" using s(1) bend first_checks(6) by linarith
  then have "s = 1" using first_checks(7) by simp
  with s(2,3) first_checks(10,11) have err: "\<bar>a T-pev (rc_p W) 0\<bar> \<le> (rc_entry W)"
    by (simp add: abs_le_iff; linarith)
  from that[OF T(1) bend err] show thesis .
qed

lemma patch_check: "residual_chain_ok 0 (rc_entry W) (rc_exit W) (rc_slices W)"
proof -
  have "rc_patch_ok W" using checked by (simp add: residual_connection_ok_def)
  then have "check_residual_patch (rc_A W) (rc_B W) (rc_b0 W) (rc_b1 W-rc_b0 W)
      (rc_p W) 0 (rc_entry W) (rc_exit W) (rc_slices W)"
    unfolding rc_patch_ok_def by (rule check_scaled_residual_patch_sound)
  then show ?thesis by (simp only: check_residual_patch_def check_residual_slice_def)
qed

lemma exit_checks:
  "rc_al W < (rc_out_lo W)" "(rc_out_hi W) < rc_ah W" "(rc_out_lo W) < (rc_out_hi W)"
  "rc_bl W < (rc_b1 W)" "(rc_b1 W) < (rc_bh W)"
  "pos01 2 (psub [(rc_level W)] (lev_p (rc_C W) (rc_A W) (rc_B W)
    [(rc_out_lo W),(rc_out_hi W)-(rc_out_lo W)] [(rc_b1 W)]))"
  using checked by (simp_all add: residual_connection_ok_def rc_exit_ok_def)

lemma patch_exit_captured:
  assumes a: "\<bar>x-pev (rc_p W) 1\<bar> \<le> (rc_exit W)"
  shows "box_margin (rc_al W) (rc_ah W) (rc_bl W) (rc_bh W) x (rc_b1 W) < 0"
    "L x (rc_b1 W) < (rc_level W)"
proof -
  have x: "(rc_out_lo W) \<le> x" "x \<le> (rc_out_hi W)"
    using a by (simp_all add: abs_le_iff)
  show "box_margin (rc_al W) (rc_ah W) (rc_bl W) (rc_bh W) x (rc_b1 W) < 0"
    using exit_checks(1,2,4,5) x by (simp add: box_margin_neg; linarith)
  let ?s = "(x-(rc_out_lo W))/((rc_out_hi W)-(rc_out_lo W))"
  have den: "0 < (rc_out_hi W)-(rc_out_lo W)" using exit_checks(3) by simp
  have "0 \<le> ?s" "?s \<le> 1" using x den by (simp_all add: divide_simps)
  moreover have "(rc_out_lo W) + ?s*((rc_out_hi W)-(rc_out_lo W)) = x"
    using den by simp
  ultimately show "L x (rc_b1 W) < (rc_level W)"
    using pos01_sound[OF exit_checks(6), of ?s] by (simp add: L_def)
qed

theorem rung_captured:
  assumes orb: "orbit_on {t0..} a b" and r: "0 \<le> r" "r \<le> 1"
    and start: "(a t0,b t0) = rc_rung W r"
  shows "\<exists>T\<ge>t0. b T = (rc_b1 W) \<and> \<bar>a T-pev (rc_p W) 1\<bar> \<le> (rc_exit W)
    \<and> box_margin (rc_al W) (rc_ah W) (rc_bl W) (rc_bh W) (a T) (b T) < 0
    \<and> L (a T) (b T) < (rc_level W)
    \<and> ((\<lambda>t. (a t,b t)) \<longlongrightarrow> (rc_destination W)) at_top"
proof -
  obtain U where U: "t0 \<le> U" "b U = (rc_b0 W)" "\<bar>a U-pev (rc_p W) 0\<bar> \<le> (rc_entry W)"
    by (rule reach_patch[OF orb r start])
  have run: "orbit_on {U..} a b" by (rule orbit_on_subset[OF orb]) (use U(1) in auto)
  have ent: "b U = b_at 0" using U(2) by simp
  obtain T where T: "U \<le> T" "b T = (rc_b1 W)" "\<bar>a T-pev (rc_p W) 1\<bar> \<le> (rc_exit W)"
    using residual_chain_reaches[OF patch_check run ent U(3)] by simp blast
  have runT: "orbit_on {T..} a b" by (rule orbit_on_subset[OF run]) (use T(1) in auto)
  have inside: "box_margin (rc_al W) (rc_ah W) (rc_bl W) (rc_bh W) (a T) (b T) < 0"
    "L (a T) (b T) < (rc_level W)"
    using patch_exit_captured[OF T(3)] T(2) by simp_all
  have limit: "((\<lambda>t. (a t,b t)) \<longlongrightarrow> (rc_destination W)) at_top"
    by (rule sublevel_box_capture[OF runT inside wall capture_unique])
  have time: "t0 \<le> T" by (rule order_trans[OF U(1) T(1)])
  show ?thesis by (intro exI[of _ T] conjI time T(2,3) inside limit)
qed

theorem checked_rung_flow:
  assumes r: "0 \<le> r" "r \<le> 1"
  defines "z \<equiv> rc_rung W r"
  defines "u \<equiv> gradient.flow 0 z"
  shows "{0..} \<subseteq> gradient.existence_ivl 0 z"
    and "\<exists>T\<ge>0. snd (u T) = rc_b1 W \<and> \<bar>fst (u T)-pev (rc_p W) 1\<bar> \<le> rc_exit W
      \<and> box_margin (rc_al W) (rc_ah W) (rc_bl W) (rc_bh W) (fst (u T)) (snd (u T)) < 0
      \<and> L (fst (u T)) (snd (u T)) < rc_level W
      \<and> (u \<longlongrightarrow> rc_destination W) at_top"
proof -
  show complete: "{0..} \<subseteq> gradient.existence_ivl 0 z"
    by (rule gradient_flow_forward_complete[OF loss_floor])
  have orb: "orbit_on {0..} (\<lambda>t. fst (u t)) (\<lambda>t. snd (u t))"
    unfolding u_def by (rule gradient_flow_orbit[OF complete])
  have start: "(fst (u 0),snd (u 0)) = rc_rung W r" by (simp add: u_def z_def)
  show "\<exists>T\<ge>0. snd (u T) = rc_b1 W \<and> \<bar>fst (u T)-pev (rc_p W) 1\<bar> \<le> rc_exit W
      \<and> box_margin (rc_al W) (rc_ah W) (rc_bl W) (rc_bh W) (fst (u T)) (snd (u T)) < 0
      \<and> L (fst (u T)) (snd (u T)) < rc_level W
      \<and> (u \<longlongrightarrow> rc_destination W) at_top"
    using rung_captured[OF orb r start] by simp
qed

end

end
