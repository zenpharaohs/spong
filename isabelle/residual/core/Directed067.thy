theory Directed067
  imports Directed067_Data Residual_Scaled Spong_Uphill.Morse
begin

interpretation d067: b_residual d067_A d067_B d067_C d067_b0 "d067_b1-d067_b0" d067_p
  by unfold_locales eval

definition d067_inventory_cells :: "morse_cell list" where
  "d067_inventory_cells =
    [Gap (-1331/100), Root (-133/10) False, Gap (-401/100), Root (-399/100) True,
     Gap (-207/100), Root (-206/100) False, Gap (-153/100), Root (-152/100) True,
     Gap (-22/100), Root (-21/100) False, Gap (477/100), Root (478/100) True,
     Gap (1032/100), Root (1033/100) False, Gap (1648/100), Root (1649/100) True, Gap 20]"

lemma d067_inventory_check: "inventory_ok 12 d067_A d067_B (-20) d067_inventory_cells"
  by eval

lemma d067_intervals:
  "root_intervals (-20) d067_inventory_cells =
    [(-1331/100,-133/10,False),(-401/100,-399/100,True),(-207/100,-206/100,False),
     (-153/100,-152/100,True),(-22/100,-21/100,False),(477/100,478/100,True),
     (1032/100,1033/100,False),(1648/100,1649/100,True)]"
  by (simp add: d067_inventory_cells_def)

lemmas d067_inventory = d067.critical_inventory[OF d067_inventory_check, unfolded d067_intervals]
lemmas d067_hessian = d067.inventory_hessian_type[OF d067_inventory_check, unfolded d067_intervals]
lemmas d067_unique = d067.inventory_unique_critical[OF d067_inventory_check, unfolded d067_intervals]

abbreviation "d067_minimum z \<equiv>
   1648/100 < snd z \<and> snd z < 1649/100 \<and>
   d067.Fa (fst z) (snd z) = 0 \<and> d067.Fb (fst z) (snd z) = 0"

definition d067_destination :: "real \<times> real" where
  "d067_destination = (THE z. d067_minimum z)"

lemma d067_minimum_unique: "\<exists>!z. d067_minimum z"
  using d067_unique[of "1648/100" "1649/100" True] by simp

lemma d067_destination_correct: "d067_minimum d067_destination"
  unfolding d067_destination_def by (rule theI'[OF d067_minimum_unique])

lemma d067_destination_positive_hessian:
  assumes "v \<noteq> 0 \<or> w \<noteq> 0"
  shows "0 < d067.hessian_form (fst d067_destination) (snd d067_destination) v w"
  using d067_hessian[of "1648/100" "1649/100" True "snd d067_destination" "fst d067_destination"]
    d067_destination_correct assms by simp

lemma d067_capture_unique:
  assumes "d067.box_margin (-1/1000) (1/1000) 13 1024 x y \<le> 0"
    "d067.Fa x y = 0" "d067.Fb x y = 0"
  shows "(x,y) = d067_destination"
proof -
  have bounds: "13 \<le> y" using assms(1) by (simp add: d067.box_margin_nonpos)
  have "\<exists>(s,t,up)\<in>set [(-1331/100,-133/10,False),(-401/100,-399/100,True),
    (-207/100,-206/100,False),(-153/100,-152/100,True),(-22/100,-21/100,False),
    (477/100,478/100,True),(1032/100,1033/100,False),(1648/100,1649/100,True)].
    s < y \<and> y < t"
    using d067_inventory(2)[of x y] assms(2,3) by blast
  then have "1648/100 < y \<and> y < 1649/100" using bounds by (auto; linarith)
  then have "d067_minimum (x,y)" using assms(2,3) by simp
  then show ?thesis unfolding d067_destination_def
    by (rule the1_equality[OF d067_minimum_unique, symmetric])
qed

definition d067_floor_poly where
  "d067_floor_poly = psub (smul (d067_C+1) d067_A) (pmul d067_B d067_B)"

lemma d067_floor_checks:
  "ray_pos d067_floor_poly (-20) (-1)"
  "pos_on 12 d067_floor_poly (-20) 20"
  "ray_pos d067_floor_poly 20 1"
  by eval+

lemma d067_loss_floor: "-1 \<le> d067.L a b"
proof -
  have "0 < pev d067_floor_poly b"
  proof (cases "b < -20")
    case True
    then show ?thesis using ray_pos_sound[OF d067_floor_checks(1), of "-20-b"] by simp
  next
    case False
    show ?thesis
    proof (cases "b > 20")
      case True
      then show ?thesis using ray_pos_sound[OF d067_floor_checks(3), of "b-20"] by simp
    next
      case False
      with \<open>\<not> b < -20\<close> show ?thesis by (intro pos_on_sound[OF d067_floor_checks(2)]) simp_all
    qed
  qed
  then show ?thesis by (intro d067.loss_bound_from_backbone[OF d067_inventory(1)])
    (simp add: d067_floor_poly_def less_imp_le)
qed

abbreviation "d067_level \<equiv> (744/1000 :: real)"

lemma d067_wall_checks:
  "0 < (d067_C-d067_level) * pev d067_A 13 - (pev d067_B 13)^2"
  "0 < (d067_C-d067_level) * pev d067_A 1024 - (pev d067_B 1024)^2"
  "pos_on 12 (psub (lev_p d067_C d067_A d067_B [-1/1000] [0,1]) [d067_level]) 13 1024"
  "pos_on 12 (psub (lev_p d067_C d067_A d067_B [1/1000] [0,1]) [d067_level]) 13 1024"
  by eval+

lemma d067_wall:
  assumes wall: "d067.box_margin (-1/1000) (1/1000) 13 1024 x y = 0"
  shows "d067_level \<le> d067.L x y"
proof -
  have bounds: "13 \<le> y" "y \<le> 1024" using wall d067.box_margin_nonpos[of "-1/1000" "1/1000" 13 1024 x y] by auto
  have edge: "x = -1/1000 \<or> x = 1/1000 \<or> y = 13 \<or> y = 1024"
    using wall unfolding d067.box_margin_def by (auto simp: max_def split: if_splits; linarith)
  have yedge: "d067_level < d067.L x y" if "y = 13 \<or> y = 1024"
  proof -
    have pos: "0 < pev d067_A y" by (rule d067_inventory(1))
    have prod: "0 < (d067_C - d067_level) * pev d067_A y - (pev d067_B y)^2"
      using that d067_wall_checks(1,2) by blast
    have low: "d067_level < d067_C - (pev d067_B y)^2 / pev d067_A y"
      using prod pos by (simp add: field_simps algebra_simps)
    have "0 \<le> pev d067_A y * (x - d067.a_star y)^2" using pos by simp
    then show ?thesis using d067.backbone_loss[OF less_imp_neq[OF pos, symmetric], of x] low by linarith
  qed
  have "d067_level < d067.L (-1/1000) y" "d067_level < d067.L (1/1000) y"
    using pos_on_sound[OF d067_wall_checks(3) bounds] pos_on_sound[OF d067_wall_checks(4) bounds]
    by (simp_all add: d067.L_def)
  with edge yedge show ?thesis by (blast intro: less_imp_le)
qed

lemma d067_first_checks:
  "gedge 10 d067_first (fst d067_left) (snd d067_left) (fst d067_right) (snd d067_right)"
  "gchain_free 10 d067_A d067_B [(d067_first,gx0 d067_first,d067_b0)]"
  "gcell_ok 10 d067_A d067_B d067_first"
  "gxb d067_first" "gsg d067_first = 1"
  "gx0 d067_first + gw d067_first = d067_b0" "gw d067_first \<noteq> 0"
  "snd d067_left \<le> d067_b0" "snd d067_right \<le> d067_b0"
  "pev d067_p 0 - d067_entry_error \<le> pev (glo d067_first) 1"
  "pev (gup d067_first) 1 \<le> pev d067_p 0 + d067_entry_error"
  by eval+

definition d067_rung :: "real \<Rightarrow> real \<times> real" where
  "d067_rung r =
    (fst d067_left + r*(fst d067_right-fst d067_left),
     snd d067_left + r*(snd d067_right-snd d067_left))"

lemma d067_reach_patch:
  assumes orb: "d067.orbit_on {t0..} a b" and r: "0 \<le> r" "r \<le> 1"
    and start: "(a t0,b t0) = d067_rung r"
  obtains T where "t0 \<le> T" "b T = d067_b0" "\<bar>a T-pev d067_p 0\<bar> \<le> d067_entry_error"
proof -
  have on: "a t0 = fst d067_left + r*(fst d067_right-fst d067_left)"
    "b t0 = snd d067_left + r*(snd d067_right-snd d067_left)"
    using start by (simp_all add: d067_rung_def)
  have edge: "gedge 10 (fst (hd [(d067_first,gx0 d067_first,d067_b0)]))
      (fst d067_left) (snd d067_left) (fst d067_right) (snd d067_right)"
    using d067_first_checks(1) by simp
  obtain U where U: "t0 \<le> U" "d067_b0 < b U"
    using d067.gedge_reach[OF d067_first_checks(2) edge orb r on] d067_first_checks(4-6)
    by (simp add: d067.gcx_def) blast
  have "(1-r)*snd d067_left + r*snd d067_right \<le> d067_b0"
    by (rule convex_bound_le[OF d067_first_checks(8,9)]) (use r in auto)
  then have entry_b: "b t0 \<le> d067_b0" by (simp add: on algebra_simps)
  obtain T where T: "t0 \<le> T" "b T = d067_b0"
    and upto: "\<And>t. t0 \<le> t \<Longrightarrow> t \<le> T \<Longrightarrow> b t \<le> d067_b0"
    using first_hit[where f=b, OF _ U(1) entry_b less_imp_le[OF U(2)]] d067.orbit_continuous[OF orb] by fastforce
  have st: "d067.gstate d067_first (a t0) (b t0)"
    using d067.gedge_sound[OF d067_first_checks(1) r] by (simp only: on)
  have upto_orbit: "d067.orbit_on {t0..T} a b" by (rule d067.orbit_on_subset[OF orb]) auto
  have "d067.gstate d067_first (a T) (b T)"
    by (rule d067.gcell_sound[OF d067_first_checks(3) upto_orbit st _ T(1) order_refl])
      (simp add: d067.gcx_def d067_first_checks(4-6) upto)
  then obtain s where s: "b T = gx0 d067_first + gw d067_first*s"
    "pev (glo d067_first) s \<le> a T" "a T \<le> pev (gup d067_first) s"
    by (auto simp: d067.gstate_def d067.gcx_def d067.gcy_def d067_first_checks(4))
  have "gw d067_first*s = gw d067_first*1" using s(1) T(2) d067_first_checks(6) by linarith
  then have "s = 1" using d067_first_checks(7) by simp
  with s(2,3) d067_first_checks(10,11) have err: "\<bar>a T-pev d067_p 0\<bar> \<le> d067_entry_error"
    by (simp add: abs_le_iff; linarith)
  from that[OF T err] show thesis .
qed

definition d067_scales :: residual_scales where
  "d067_scales = RScales (2^8)
    (2^85)
    (2^736 * 5^12 * 9303709282450160613813438507)
    (2^654 * 5^12 * 9303709282450160613813438507)
    (2^574 * 5^12 * 693)
    (2^1436 * 5^23 * 86559006412349282486456455086053135671559531786670389049)
    (2^1355 * 5^23 * 6447470532737961305372712885351)
    (2^816 * 5^12 * 9303709282450160613813438507)
    (2^7 * 5^3 * 1198783046533000349911012684346382322334943336844501187898076705599)"

lemma d067_scaled_eval:
  "check_scaled_residual_patch d067_A d067_B d067_b0 (d067_b1-d067_b0) d067_p d067_scales
    0 d067_entry_error d067_exit_error d067_slices"
  by eval

lemma d067_patch_eval:
  "check_residual_patch d067_A d067_B d067_b0 (d067_b1-d067_b0) d067_p
    0 d067_entry_error d067_exit_error d067_slices"
  by (rule check_scaled_residual_patch_sound[OF d067_scaled_eval])

lemma d067_patch_check: "d067.residual_chain_ok 0 d067_entry_error d067_exit_error d067_slices"
  using d067_patch_eval by (simp only: check_residual_patch_def check_residual_slice_def)

definition d067_exit_lo where "d067_exit_lo = pev d067_p 1-d067_exit_error"
definition d067_exit_hi where "d067_exit_hi = pev d067_p 1+d067_exit_error"

lemma d067_exit_checks:
  "-1/1000 < d067_exit_lo" "d067_exit_hi < 1/1000" "d067_exit_lo < d067_exit_hi"
  "13 < d067_b1" "d067_b1 < 1024"
  "pos01 2 (psub [d067_level] (lev_p d067_C d067_A d067_B
    [d067_exit_lo,d067_exit_hi-d067_exit_lo] [d067_b1]))"
  by eval+

lemma d067_patch_exit_captured:
  assumes a: "\<bar>x-pev d067_p 1\<bar> \<le> d067_exit_error"
  shows "d067.box_margin (-1/1000) (1/1000) 13 1024 x d067_b1 < 0"
    "d067.L x d067_b1 < d067_level"
proof -
  have x: "d067_exit_lo \<le> x" "x \<le> d067_exit_hi"
    using a unfolding d067_exit_lo_def d067_exit_hi_def by (simp_all add: abs_le_iff)
  show "d067.box_margin (-1/1000) (1/1000) 13 1024 x d067_b1 < 0"
    using d067_exit_checks(1,2,4,5) x by (simp add: d067.box_margin_neg; linarith)
  let ?s = "(x-d067_exit_lo)/(d067_exit_hi-d067_exit_lo)"
  have den: "0 < d067_exit_hi-d067_exit_lo" using d067_exit_checks(3) by simp
  have "0 \<le> ?s" "?s \<le> 1" using x den by (simp_all add: divide_simps)
  moreover have "d067_exit_lo + ?s*(d067_exit_hi-d067_exit_lo) = x"
    using den by simp
  ultimately show "d067.L x d067_b1 < d067_level"
    using pos01_sound[OF d067_exit_checks(6), of ?s] by (simp add: d067.L_def)
qed

theorem d067_rung_captured:
  assumes orb: "d067.orbit_on {t0..} a b" and r: "0 \<le> r" "r \<le> 1"
    and start: "(a t0,b t0) = d067_rung r"
  shows "\<exists>T\<ge>t0. b T = d067_b1 \<and> \<bar>a T-pev d067_p 1\<bar> \<le> d067_exit_error
    \<and> d067.box_margin (-1/1000) (1/1000) 13 1024 (a T) (b T) < 0
    \<and> d067.L (a T) (b T) < d067_level
    \<and> ((\<lambda>t. (a t,b t)) \<longlongrightarrow> d067_destination) at_top"
proof -
  obtain U where U: "t0 \<le> U" "b U = d067_b0" "\<bar>a U-pev d067_p 0\<bar> \<le> d067_entry_error"
    by (rule d067_reach_patch[OF orb r start])
  have run: "d067.orbit_on {U..} a b" by (rule d067.orbit_on_subset[OF orb]) (use U(1) in auto)
  have ent: "b U = d067.b_at 0" using U(2) by simp
  obtain T where T: "U \<le> T" "b T = d067_b1" "\<bar>a T-pev d067_p 1\<bar> \<le> d067_exit_error"
    using d067.residual_chain_reaches[OF d067_patch_check run ent U(3)] by simp blast
  have runT: "d067.orbit_on {T..} a b" by (rule d067.orbit_on_subset[OF run]) (use T(1) in auto)
  have inside: "d067.box_margin (-1/1000) (1/1000) 13 1024 (a T) (b T) < 0"
    "d067.L (a T) (b T) < d067_level"
    using d067_patch_exit_captured[OF T(3)] T(2) by simp_all
  have limit: "((\<lambda>t. (a t,b t)) \<longlongrightarrow> d067_destination) at_top"
    by (rule d067.sublevel_box_capture[OF runT inside d067_wall d067_capture_unique])
  have time: "t0 \<le> T" by (rule order_trans[OF U(1) T(1)])
  show ?thesis by (intro exI[of _ T] conjI time T(2,3) inside limit)
qed

end
