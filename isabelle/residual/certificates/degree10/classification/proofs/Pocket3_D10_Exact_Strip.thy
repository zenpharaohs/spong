theory Pocket3_D10_Exact_Strip
  imports "Pocket3_D10_Endpoint_Isolators"
    "Pocket3_D10_Confinement"
begin

definition degree10_complete_pair where
  "degree10_complete_pair i p z s t \<longleftrightarrow>
    0 < p \<and> D.gradient.existence_ivl p 0 z = UNIV \<and>
    (D.gradient.flow p 0 z \<longlongrightarrow> s) at_bot \<and>
    (D.gradient.flow p 0 z \<longlongrightarrow> t) at_top \<and>
    D.gradient_flow_field p s = 0 \<and> D.gradient_flow_field p t = 0 \<and>
    D.hessian_det p (fst s) (snd s) < 0 \<and> D.hessian_det p (fst t) (snd t) < 0 \<and>
    fst (source_box i) < snd s \<and> snd s < snd (source_box i) \<and>
    fst (target_box i) < snd t \<and> snd t < snd (target_box i)"

lemma complete_pair_from_connection:
  "degree10_connection i p \<longleftrightarrow> (\<exists>z s t. degree10_complete_pair i p z s t)"
proof
  assume "degree10_connection i p"
  then obtain z s t where orb: "D.orbit_on p UNIV (\<lambda>u. fst (z u)) (\<lambda>u. snd (z u))"
    and rest: "0 < p" "(z \<longlongrightarrow> s) at_bot" "(z \<longlongrightarrow> t) at_top"
       "D.gradient_flow_field p s = 0" "D.gradient_flow_field p t = 0"
       "D.hessian_det p (fst s) (snd s) < 0" "D.hessian_det p (fst t) (snd t) < 0"
       "fst (source_box i) < snd s" "snd s < snd (source_box i)"
       "fst (target_box i) < snd t" "snd t < snd (target_box i)"
    unfolding degree10_connection_def by blast
  from orbit_is_flow[OF orb] rest
  have "degree10_complete_pair i p (z 0) s t"
    unfolding degree10_complete_pair_def by simp
  then show "\<exists>z s t. degree10_complete_pair i p z s t" by blast
next
  assume "\<exists>z s t. degree10_complete_pair i p z s t"
  then obtain z s t where pair: "degree10_complete_pair i p z s t" by blast
  then have all: "D.gradient.existence_ivl p 0 z = UNIV" unfolding degree10_complete_pair_def by blast
  let ?q = "D.gradient.flow p 0 z"
  have orb: "D.orbit_on p UNIV (\<lambda>u. fst (?q u)) (\<lambda>u. snd (?q u))"
    by (rule D.gradient_flow_orbit) (simp add: all)
  from pair orb show "degree10_connection i p"
    unfolding degree10_complete_pair_def degree10_connection_def
    by (intro conjI exI[of _ ?q] exI[of _ s] exI[of _ t]) blast+
qed

lemma wall_order:
  "snd (source_box Wall1) < fst (target_box Wall1)"
  "snd (source_box Wall2) < fst (target_box Wall2)"
  "snd (source_box Wall3) < fst (target_box Wall3)"
  by eval+

lemma complete_pair_coordinates:
  assumes pair: "degree10_complete_pair i p z s t"
    and source: "critical_box_ok A B (source_box i)"
      "root_ok 8 (smul e B) (fst (source_box i)) (snd (source_box i)) True"
      "e \<noteq> 0"
    and order: "snd (source_box i) < fst (target_box i)"
  shows "fst s = 0" "pev B (snd s) = 0" "0 < pev A (snd s)"
    "0 < pev (pder (smul e B)) (snd s)" "snd s < snd t" "z \<noteq> s" "z \<noteq> t"
proof -
  from pair have p: "0 < p" and stat: "D.gradient_flow_field p s = 0" "D.gradient_flow_field p t = 0"
    and b: "fst (source_box i) < snd s" "snd s < snd (source_box i)"
      "fst (target_box i) < snd t" "snd t < snd (target_box i)"
    and all: "D.gradient.existence_ivl p 0 z = UNIV"
    and lim: "(D.gradient.flow p 0 z \<longlongrightarrow> s) at_bot"
      "(D.gradient.flow p 0 z \<longlongrightarrow> t) at_top"
    unfolding degree10_complete_pair_def by blast+
  show "fst s = 0" "pev B (snd s) = 0" "0 < pev A (snd s)"
    "0 < pev (pder (smul e B)) (snd s)"
    by (rule checked_source_coordinates[OF p stat(1) source b(1,2)])+
  have st: "snd s < snd t" using b order by linarith
  then have "s \<noteq> t" by auto
  from model.complete_connection_nonstationary[OF all lim this, of 0] stat show "z \<noteq> s" "z \<noteq> t" by auto
  show "snd s < snd t" by (rule st)
qed

context
  fixes p e :: real
begin

interpretation S: model "smul p A" "smul e B" C .

lemma complete_pair_strip:
  assumes pair: "degree10_complete_pair i p z s t"
    and sign: "e = 1 \<or> e = -1"
    and source: "fst s = 0" "pev B (snd s) = 0" "0 < pev A (snd s)"
    and order: "snd s < snd t"
    and target: "0 < pev A (snd t)" "0 < pev (pder A) (snd t)" "0 < pev (smul e B) (snd t)"
    and flank: "\<And>u. snd t \<le> snd (D.gradient.flow p 0 z u) \<Longrightarrow>
       e * fst (D.gradient.flow p 0 z u) < e * fst t"
      "\<And>u v. snd t \<le> snd (D.gradient.flow p 0 z u) \<Longrightarrow> u \<le> v \<Longrightarrow>
        snd t \<le> snd (D.gradient.flow p 0 z v)"
  shows "snd (D.gradient.flow p 0 z T) \<in> {snd s<..<snd t}"
proof -
  let ?q = "D.gradient.flow p 0 z"
  let ?a = "\<lambda>u. e * fst (?q u)"
  let ?b = "\<lambda>u. snd (?q u)"
  let ?x = "e * fst t"
  let ?t = "snd t"
  from pair have p: "0 < p" and all: "D.gradient.existence_ivl p 0 z = UNIV"
    and lim: "(?q \<longlongrightarrow> s) at_bot" "(?q \<longlongrightarrow> t) at_top"
    and stat: "D.gradient_flow_field p t = 0"
    and det: "D.hessian_det p (fst t) (snd t) < 0" unfolding degree10_complete_pair_def by blast+
  have pa: "0 \<le> pev (smul p A) (snd s)" using p source by simp
  have s: "(?q \<longlongrightarrow> (0,snd s)) at_bot" using lim(1) source(1)
    by (metis prod.collapse)
  have t: "(?q \<longlongrightarrow> (fst t,snd t)) at_top" using lim(2) by simp
  have lower: "snd s < ?b T"
    by (rule model.complete_connection_above_B_root[OF all s t order source(2) pa])
  have statp: "D.gradient_flow_field p (fst t,snd t) = 0" using stat by simp
  have signed_stat: "S.gradient_flow_field (?x,?t) = 0"
    using statp sign by (auto simp: D.gradient_flow_field_def S.gradient_flow_field_def
      D.Fa_def S.Fa_def D.Fb_def S.Fb_def planar_field.Fb_def wall_pder_smul
      zero_prod_def power2_eq_square algebra_simps)
  have sd: "S.hessian_det ?x ?t < 0" using det sign
    by (auto simp: S.hessian_det_def D.hessian_det_def wall_pder_smul power2_eq_square algebra_simps)
  have At: "0 < pev (smul p A) ?t" using target(1) p by simp
  have Apt: "0 < pev (pder (smul p A)) ?t" using target(2) p by (simp add: wall_pder_smul)
  have "pev (smul e B) ?t = ?x * pev (smul p A) ?t"
    using signed_stat by (simp add: S.gradient_flow_field_def S.Fa_def zero_prod_def)
  with target(3) sign have "0 < ?x * pev (smul p A) ?t" by auto
  then have x: "0 < ?x" by (rule zero_less_mult_pos2[OF _ At])
  have orb: "S.orbit_on UNIV ?a ?b"
    by (rule signed_amplitude_orbit[OF sign D.gradient_flow_orbit]) (simp add: all)
  have signed_lim: "((\<lambda>u. (?a u,?b u)) \<longlongrightarrow> (?x,?t)) at_top"
    by (intro tendsto_Pair tendsto_mult tendsto_const tendsto_fst[OF lim(2)] tendsto_snd[OF lim(2)])
  have "s \<noteq> t" using order by auto
  note nz = model.complete_connection_nonstationary[OF all lim this]
  have moving: "(?a u,?b u) \<noteq> (?x,?t)" for u
    using sign stat nz[of u] by (cases "?q u"; cases t) auto
  have upper: "?b T < ?t"
  proof (rule ccontr)
    assume "\<not> ?b T < ?t"
    then have start: "?t \<le> ?b T" by simp
    have "eventually (\<lambda>u. ?a u \<le> ?x \<and> ?t \<le> ?b u) at_top"
    proof (rule eventually_at_top_linorderI[of T])
      fix u assume "T \<le> u"
      from flank(2)[OF start this] flank(1)[of u] show "?a u \<le> ?x \<and> ?t \<le> ?b u" by simp
    qed
    from model.saddle_cannot_approach_mixed_quadrant[OF orb signed_lim moving signed_stat sd x At Apt this]
    show False .
  qed
  from lower upper show ?thesis by simp
qed

end

theorem wall1_complete_pair_strip:
  assumes pair: "degree10_complete_pair Wall1 p z s t"
  shows "snd (D.gradient.flow p 0 z T) \<in> {snd s<..<snd t}"
proof -
  let ?q = "D.gradient.flow p 0 z"
  let ?e = "(-1::real)"
  have sg: "?e \<noteq> 0" by simp
  have root: "root_ok 8 (smul ?e B) (fst (source_box Wall1)) (snd (source_box Wall1)) True"
    using checked_B_source_boxes(1) by (simp only: smul_unit)
  note coords = complete_pair_coordinates[OF pair checked_endpoint_boxes(1) root sg wall_order(1)]
  from pair have p: "0 < p" and all: "D.gradient.existence_ivl p 0 z = UNIV"
    and lim: "(?q \<longlongrightarrow> s) at_bot" "(?q \<longlongrightarrow> t) at_top"
    and stat: "D.gradient_flow_field p t = 0"
    and box: "590/10^7 \<le> snd t" "snd t \<le> 591/10^7"
    unfolding degree10_complete_pair_def target_box.simps by auto
  have s: "s = (0,snd s)" using coords(1) by (cases s) simp
  have past: "(?q \<longlongrightarrow> (0,snd s)) at_bot" by (subst s[symmetric]) (rule lim(1))
  have future: "(?q \<longlongrightarrow> (fst t,snd t)) at_top" using lim(2) by simp
  have stat': "D.gradient_flow_field p (fst t,snd t) = 0" using stat by simp
  from pocket1_barrier(1) obtain R where R: "25018129/100000000000 < R" "R < 2501813/10000000000" "pev B R = 0" by auto
  have margins: "(591/10^7::real) < 25018129/100000000000" "(2501813/10000000000::real) \<le> 25019/100000000" "(591/10^7::real) \<le> 25019/100000000" by eval+
  have rh: "591/10^7 < R" by (rule less_trans[OF margins(1) R(1)])
  have rm: "R \<le> 25019/100000000" by (rule order_trans[OF less_imp_le[OF R(2)] margins(2)])
  have tm: "snd t \<le> 25019/100000000" by (rule order_trans[OF box(2) margins(3)])
  have nz: "z \<noteq> (0,snd s)" by (subst s[symmetric]) (rule coords(6))
  have nt: "z \<noteq> (fst t,snd t)" using coords(7) by simp
  note flank = wall1_no_right_approach[OF p box R(3) rh rm all past future nz nt coords(5) stat']
  have out: "?e * fst (?q u) < ?e * fst t" if "snd t \<le> snd (?q u)" for u
    using flank(1)[of u] that by auto
  have B: "0 < pev (smul ?e B) (snd t)"
    using pos_on_sound[OF target_geometry(4) box] by (simp only: smul_unit)
  show ?thesis
    by (rule complete_pair_strip[OF pair pocket_signs(1) coords(1-3,5)
        pos_on_sound[OF target_geometry(7) box(1) tm]
        pos_on_sound[OF target_geometry(1) box] B out flank(2)])
qed

theorem wall2_complete_pair_strip:
  assumes pair: "degree10_complete_pair Wall2 p z s t"
  shows "snd (D.gradient.flow p 0 z T) \<in> {snd s<..<snd t}"
proof -
  let ?q = "D.gradient.flow p 0 z"
  let ?e = "(1::real)"
  have sg: "?e \<noteq> 0" by simp
  have root: "root_ok 8 (smul ?e B) (fst (source_box Wall2)) (snd (source_box Wall2)) True"
    using checked_B_source_boxes(2) by (simp only: smul_unit)
  note coords = complete_pair_coordinates[OF pair checked_endpoint_boxes(3) root sg wall_order(2)]
  from pair have p: "0 < p" and all: "D.gradient.existence_ivl p 0 z = UNIV"
    and lim: "(?q \<longlongrightarrow> s) at_bot" "(?q \<longlongrightarrow> t) at_top"
    and stat: "D.gradient_flow_field p t = 0"
    and box: "388379/100000000 \<le> snd t" "snd t \<le> 19419/5000000"
    unfolding degree10_complete_pair_def target_box.simps by auto
  have s: "s = (0,snd s)" using coords(1) by (cases s) simp
  have past: "(?q \<longlongrightarrow> (0,snd s)) at_bot" by (subst s[symmetric]) (rule lim(1))
  have future: "(?q \<longlongrightarrow> (fst t,snd t)) at_top" using lim(2) by simp
  have stat': "D.gradient_flow_field p (fst t,snd t) = 0" using stat by simp
  from pocket2_barrier(1) obtain R where R: "160011759/10000000000 < R" "R < 2000147/125000000" "pev B R = 0" by auto
  have margins: "(19419/5000000::real) < 160011759/10000000000" "(2000147/125000000::real) \<le> 800059/50000000" "(19419/5000000::real) \<le> 800059/50000000" by eval+
  have rh: "19419/5000000 < R" by (rule less_trans[OF margins(1) R(1)])
  have rm: "R \<le> 800059/50000000" by (rule order_trans[OF less_imp_le[OF R(2)] margins(2)])
  have tm: "snd t \<le> 800059/50000000" by (rule order_trans[OF box(2) margins(3)])
  have nz: "z \<noteq> (0,snd s)" by (subst s[symmetric]) (rule coords(6))
  have nt: "z \<noteq> (fst t,snd t)" using coords(7) by simp
  note flank = wall2_no_right_approach[OF p box R(3) rh rm all past future nz nt coords(5) stat']
  have out: "?e * fst (?q u) < ?e * fst t" if "snd t \<le> snd (?q u)" for u
    using flank(1)[of u] that by auto
  have B: "0 < pev (smul ?e B) (snd t)"
    using pos_on_sound[OF target_geometry(5) box] by (simp only: smul_unit)
  show ?thesis
    by (rule complete_pair_strip[OF pair pocket_signs(2) coords(1-3,5)
        pos_on_sound[OF target_geometry(8) box(1) tm]
        pos_on_sound[OF target_geometry(2) box] B out flank(2)])
qed

theorem wall3_complete_pair_strip:
  assumes pair: "degree10_complete_pair Wall3 p z s t"
  shows "snd (D.gradient.flow p 0 z T) \<in> {snd s<..<snd t}"
proof -
  let ?q = "D.gradient.flow p 0 z"
  let ?e = "(-1::real)"
  have sg: "?e \<noteq> 0" by simp
  have root: "root_ok 8 (smul ?e B) (fst (source_box Wall3)) (snd (source_box Wall3)) True"
    using checked_B_source_boxes(3) by (simp only: smul_unit)
  note coords = complete_pair_coordinates[OF pair checked_endpoint_boxes(5) root sg wall_order(3)]
  from pair have p: "0 < p" and all: "D.gradient.existence_ivl p 0 z = UNIV"
    and lim: "(?q \<longlongrightarrow> s) at_bot" "(?q \<longlongrightarrow> t) at_top"
    and stat: "D.gradient_flow_field p t = 0"
    and box: "7021/31250 \<le> snd t" "snd t \<le> 22467201/100000000"
    unfolding degree10_complete_pair_def target_box.simps by auto
  have s: "s = (0,snd s)" using coords(1) by (cases s) simp
  have past: "(?q \<longlongrightarrow> (0,snd s)) at_bot" by (subst s[symmetric]) (rule lim(1))
  have future: "(?q \<longlongrightarrow> (fst t,snd t)) at_top" using lim(2) by simp
  have stat': "D.gradient_flow_field p (fst t,snd t) = 0" using stat by simp
  from pocket3_barrier(1) obtain R where R: "5117321519/5000000000 < R" "R < 63966519/62500000" "pev B R = 0" by auto
  have margins: "(22467201/100000000::real) < 5117321519/5000000000" "(63966519/62500000::real) \<le> 63966519/62500000" "(22467201/100000000::real) \<le> 63966519/62500000" by eval+
  have rh: "22467201/100000000 < R" by (rule less_trans[OF margins(1) R(1)])
  have rm: "R \<le> 63966519/62500000" by (rule order_trans[OF less_imp_le[OF R(2)] margins(2)])
  have tm: "snd t \<le> 63966519/62500000" by (rule order_trans[OF box(2) margins(3)])
  have nz: "z \<noteq> (0,snd s)" by (subst s[symmetric]) (rule coords(6))
  have nt: "z \<noteq> (fst t,snd t)" using coords(7) by simp
  note flank = wall3_no_right_approach[OF p box R(3) rh rm all past future nz nt coords(5) stat']
  have out: "?e * fst (?q u) < ?e * fst t" if "snd t \<le> snd (?q u)" for u
    using flank(1)[of u] that by auto
  have B: "0 < pev (smul ?e B) (snd t)"
    using pos_on_sound[OF target_geometry(6) box] by (simp only: smul_unit)
  show ?thesis
    by (rule complete_pair_strip[OF pair pocket_signs(1) coords(1-3,5)
        pos_on_sound[OF target_geometry(9) box(1) tm]
        pos_on_sound[OF target_geometry(3) box] B out flank(2)])
qed

end
