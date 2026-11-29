theory Pocket3_D10_Global_Walls
  imports "Pocket3_D10_Checked_Reference"
    "Pocket3_D10_Normalized_Pair"
    "Pocket3_D10_Rotated_Comparison"
begin

context fixes e :: real
begin

interpretation N: model A "smul e B" 0 .

lemma unique_degree10_parameter_from_reference:
  assumes candidate: "degree10_complete_pair i p z s t"
    and reference: "degree10_complete_pair i q w S T"
    and sign: "e = 1 \<or> e = -1"
    and boxes: "critical_box_ok A B (source_box i)" "critical_box_ok A B (target_box i)"
    and inside: "\<And>v. snd (D.gradient.flow p 0 z v) \<in> {snd s<..<snd t}"
    and speed: "\<And>v. 0 < e * D.Fa q (fst (D.gradient.flow q 0 w v)) (snd (D.gradient.flow q 0 w v))"
      "\<And>v. 0 < D.Fb q (fst (D.gradient.flow q 0 w v)) (snd (D.gradient.flow q 0 w v))"
    and coupling:
      "0 < flow_coupling A (smul e B) (fst (norm_map p e s)) (snd s)"
      "flow_coupling A (smul e B) (fst (norm_map p e t)) (snd t) < 0"
    and order: "snd s < snd t"
  shows "p=q"
proof -
  from candidate reference have p: "0 < p" and q: "0 < q"
    and stat: "D.gradient_flow_field p s = 0" "D.gradient_flow_field q S = 0"
      "D.gradient_flow_field p t = 0" "D.gradient_flow_field q T = 0"
    and sb: "fst (source_box i) < snd s" "snd s < snd (source_box i)"
      "fst (source_box i) < snd S" "snd S < snd (source_box i)"
    and tb: "fst (target_box i) < snd t" "snd t < snd (target_box i)"
      "fst (target_box i) < snd T" "snd T < snd (target_box i)"
    unfolding degree10_complete_pair_def by blast+
  note sameS = checked_box_scaling[OF p q stat(1,2) boxes(1) sb]
  note sameT = checked_box_scaling[OF p q stat(3,4) boxes(2) tb]
  have sx: "fst (norm_map q e S) = fst (norm_map p e s)"
    and tx: "fst (norm_map q e T) = fst (norm_map p e t)"
    using sameS(2) sameT(2) by (simp_all add: mult_ac)
  have st: "snd S < snd T" using sameS(1) sameT(1) order by simp
  let ?l = "snd s"
  let ?r = "snd t"
  let ?x = "fst (norm_map p e s)"
  let ?y = "fst (norm_map p e t)"
  let ?f0 = "flow_diagonal_a A ?l"
  let ?h0 = "flow_coupling A (smul e B) ?x ?l"
  let ?c0 = "flow_diagonal_b A (smul e B) ?x ?l"
  let ?f1 = "-flow_diagonal_a A ?r"
  let ?h1 = "-flow_coupling A (smul e B) ?y ?r"
  let ?c1 = "-flow_diagonal_b A (smul e B) ?y ?r"
  let ?k0 = "\<lambda>m. saddle_slope ?f0 ?h0 ?c0 m"
  let ?k1 = "\<lambda>m. saddle_slope ?f1 ?h1 ?c1 m"
  let ?a = "\<lambda>v. fst (norm_path p e z v)"
  let ?b = "\<lambda>v. snd (norm_path p e z v)"
  let ?A = "\<lambda>v. fst (norm_path q e w v)"
  let ?B = "\<lambda>v. snd (norm_path q e w v)"
  note cn = normalize_pair_data[OF candidate sign]
  note rn = normalize_pair_data[OF reference sign]
  have pn: "0 < p^2" and qn: "0 < q^2" using p q by auto
  have s1: "(1::real)=1 \<or> (1::real)= -1" and s2: "(-1::real)=1 \<or> (-1::real)= -1" by simp_all
  from saddle_matrix_signs[OF s1 cn(7)] have d0: "?f0 * ?c0 < ?h0^2"
    by (simp add: mult.assoc)
  from saddle_matrix_signs[OF s2 cn(8)] have d1: "?f1 * ?c1 < ?h1^2"
    by (simp add: mult.assoc)
  have h1: "0 < ?h1" using coupling(2) by simp
  have kL: "?k0 (p^2) < ?k0 (q^2)" if "p^2 < q^2"
    by (rule saddle_slope_increasing[OF pn that coupling(1) d0])
  have kL': "?k0 (q^2) < ?k0 (p^2)" if "q^2 < p^2"
    by (rule saddle_slope_increasing[OF qn that coupling(1) d0])
  have kR: "?k1 (p^2) < ?k1 (q^2)" if "p^2 < q^2"
    by (rule saddle_slope_increasing[OF pn that h1 d1])
  have kR': "?k1 (q^2) < ?k1 (p^2)" if "q^2 < p^2"
    by (rule saddle_slope_increasing[OF qn that h1 d1])
  have sp: "0 < N.Fa (?A u) (?B u)" "0 < N.Fb (?A u) (?B u)" for u
    using normalized_reference_speed[OF q sign speed(1)[of "q * u"] speed(2)[of "q * u"]]
    by simp_all
  have lims: "(?b \<longlongrightarrow> ?l) at_bot" "(?b \<longlongrightarrow> ?r) at_top"
    "(?B \<longlongrightarrow> ?l) at_bot" "(?B \<longlongrightarrow> ?r) at_top"
    using tendsto_snd[OF cn(3)] tendsto_snd[OF cn(4)] tendsto_snd[OF rn(3)] tendsto_snd[OF rn(4)]
      sameS(1) sameT(1) by simp_all
  have contained: "?b u \<in> {?l<..<?r}" for u using inside[of "p * u"] by simp
  have coupr: "0 < flow_coupling A (smul e B) (fst (norm_map q e S)) (snd S)"
    "flow_coupling A (smul e B) (fst (norm_map q e T)) (snd T) < 0"
  proof -
    show "0 < flow_coupling A (smul e B) (fst (norm_map q e S)) (snd S)"
      by (subst sx, subst sameS(1)[symmetric], rule coupling(1))
    show "flow_coupling A (smul e B) (fst (norm_map q e T)) (snd T) < 0"
      by (subst tx, subst sameT(1)[symmetric], rule coupling(2))
  qed
  have cs:
    "eventually (\<lambda>u. \<bar>?a u-?x-?k0 (p^2)*(?b u-?l)\<bar> < d*\<bar>?b u-?l\<bar>) at_bot"
    "eventually (\<lambda>u. \<bar>?a u-?y-?k1 (p^2)*(?b u-?r)\<bar> < d*\<bar>?b u-?r\<bar>) at_top"
    if "0 < d" for d using normalized_pair_endpoint_sides[OF candidate sign order coupling that] by simp_all
  have rs:
    "eventually (\<lambda>u. \<bar>?A u-?x-?k0 (q^2)*(?B u-?l)\<bar> < d*\<bar>?B u-?l\<bar>) at_bot"
    "eventually (\<lambda>u. \<bar>?A u-?y-?k1 (q^2)*(?B u-?r)\<bar> < d*\<bar>?B u-?r\<bar>) at_top"
    if "0 < d" for d
    using normalized_pair_endpoint_sides[OF reference sign st coupr that]
    by (simp_all only: sx tx sameS(1) sameT(1))
  have same: "p^2 = q^2"
    by (rule comparison_from_saddle_slopes[where F=N.Fa and G=N.Fb, OF cn(1,2) rn(1,2)
        sp lims contained kL kL' kR kR' cs rs])
  from p q same show ?thesis by (auto simp: power2_eq_iff)
qed

end

theorem wall1_globally_unique:
  "\<exists>L. scale1 * Pocket3_D10_Wall.lower < L \<and> L < scale1 * Pocket3_D10_Wall.upper \<and>
    degree10_connection Wall1 L \<and> (\<forall>p. degree10_connection Wall1 p \<longrightarrow> p=L)"
proof -
  from wall1[unfolded checked_wall_def] obtain L where L:
    "scale1 * Pocket3_D10_Wall.lower < L" "L < scale1 * Pocket3_D10_Wall.upper"
    "degree10_connection Wall1 L" "Pocket3_D10_Original_Wall.signed_gap L = 0" by blast
  from wall1_physical_reference[OF L(1,2,4)] obtain w S T where reference:
    "degree10_complete_pair Wall1 L w S T"
    "\<And>u. 0 < (-1::real) * D.Fa L (fst (D.gradient.flow L 0 w u)) (snd (D.gradient.flow L 0 w u))"
    "\<And>u. 0 < D.Fb L (fst (D.gradient.flow L 0 w u)) (snd (D.gradient.flow L 0 w u))" by blast
  have unique: "p=L" if conn: "degree10_connection Wall1 p" for p
  proof -
    let ?e = "(-1::real)"
    from conn[unfolded complete_pair_from_connection] obtain z s t
      where candidate: "degree10_complete_pair Wall1 p z s t" by blast
    have sig: "?e \<noteq> 0" by simp
    have cb: "root_ok 8 (smul ?e B) (fst (source_box Wall1)) (snd (source_box Wall1)) True"
      using checked_B_source_boxes(1) by (simp only: smul_unit)
    note source = complete_pair_coordinates[OF candidate checked_endpoint_boxes(1) cb sig wall_order(1)]
    from candidate have t: "590/10^7 \<le> snd t" "snd t \<le> 591/10^7"
      unfolding degree10_complete_pair_def target_box.simps by auto
    have far: "(591/10^7::real) \<le> 25019/100000000" by eval
    have tt: "snd t \<le> 25019/100000000" by (rule order_trans[OF t(2) far])
    have B: "0 < pev (smul ?e B) (snd t)"
      using pos_on_sound[OF target_geometry(4) t] by (simp only: smul_unit)
    note slopes = normalized_pair_couplings[OF candidate pocket_signs(1) source(1,4)
      pos_on_sound[OF target_geometry(7) t(1) tt] B pos_on_sound[OF target_geometry(1) t]]
    show ?thesis
      apply (rule unique_degree10_parameter_from_reference[OF candidate reference(1) pocket_signs(1)
         checked_endpoint_boxes(1,2)])
        apply (rule wall1_complete_pair_strip[OF candidate])
      using reference(2,3) slopes source(5) by simp_all
  qed
  from L unique show ?thesis by blast
qed

theorem wall2_globally_unique:
  "\<exists>L. scale2 * Pocket3_D10_Second_Wall.lower < L \<and> L < scale2 * Pocket3_D10_Second_Wall.upper \<and>
    degree10_connection Wall2 L \<and> (\<forall>p. degree10_connection Wall2 p \<longrightarrow> p=L)"
proof -
  from wall2[unfolded checked_wall_def] obtain L where L:
    "scale2 * Pocket3_D10_Second_Wall.lower < L" "L < scale2 * Pocket3_D10_Second_Wall.upper"
    "degree10_connection Wall2 L" "Pocket3_D10_Second_Original_Wall.signed_gap L = 0" by blast
  from wall2_physical_reference[OF L(1,2,4)] obtain w S T where reference:
    "degree10_complete_pair Wall2 L w S T"
    "\<And>u. 0 < (1::real) * D.Fa L (fst (D.gradient.flow L 0 w u)) (snd (D.gradient.flow L 0 w u))"
    "\<And>u. 0 < D.Fb L (fst (D.gradient.flow L 0 w u)) (snd (D.gradient.flow L 0 w u))" by blast
  have unique: "p=L" if conn: "degree10_connection Wall2 p" for p
  proof -
    let ?e = "(1::real)"
    from conn[unfolded complete_pair_from_connection] obtain z s t
      where candidate: "degree10_complete_pair Wall2 p z s t" by blast
    have sig: "?e \<noteq> 0" by simp
    have cb: "root_ok 8 (smul ?e B) (fst (source_box Wall2)) (snd (source_box Wall2)) True"
      using checked_B_source_boxes(2) by (simp only: smul_unit)
    note source = complete_pair_coordinates[OF candidate checked_endpoint_boxes(3) cb sig wall_order(2)]
    from candidate have t: "388379/100000000 \<le> snd t" "snd t \<le> 19419/5000000"
      unfolding degree10_complete_pair_def target_box.simps by auto
    have far: "(19419/5000000::real) \<le> 800059/50000000" by eval
    have tt: "snd t \<le> 800059/50000000" by (rule order_trans[OF t(2) far])
    have B: "0 < pev (smul ?e B) (snd t)"
      using pos_on_sound[OF target_geometry(5) t] by (simp only: smul_unit)
    note slopes = normalized_pair_couplings[OF candidate pocket_signs(2) source(1,4)
      pos_on_sound[OF target_geometry(8) t(1) tt] B pos_on_sound[OF target_geometry(2) t]]
    show ?thesis
      apply (rule unique_degree10_parameter_from_reference[OF candidate reference(1) pocket_signs(2)
         checked_endpoint_boxes(3,4)])
        apply (rule wall2_complete_pair_strip[OF candidate])
      using reference(2,3) slopes source(5) by simp_all
  qed
  from L unique show ?thesis by blast
qed

theorem wall3_globally_unique:
  "\<exists>L. scale3 * Pocket3_D10_Third_Wall.lower < L \<and> L < scale3 * Pocket3_D10_Third_Wall.upper \<and>
    degree10_connection Wall3 L \<and> (\<forall>p. degree10_connection Wall3 p \<longrightarrow> p=L)"
proof -
  from wall3[unfolded checked_wall_def] obtain L where L:
    "scale3 * Pocket3_D10_Third_Wall.lower < L" "L < scale3 * Pocket3_D10_Third_Wall.upper"
    "degree10_connection Wall3 L" "Pocket3_D10_Third_Original_Wall.signed_gap L = 0" by blast
  from wall3_physical_reference[OF L(1,2,4)] obtain w S T where reference:
    "degree10_complete_pair Wall3 L w S T"
    "\<And>u. 0 < (-1::real) * D.Fa L (fst (D.gradient.flow L 0 w u)) (snd (D.gradient.flow L 0 w u))"
    "\<And>u. 0 < D.Fb L (fst (D.gradient.flow L 0 w u)) (snd (D.gradient.flow L 0 w u))" by blast
  have unique: "p=L" if conn: "degree10_connection Wall3 p" for p
  proof -
    let ?e = "(-1::real)"
    from conn[unfolded complete_pair_from_connection] obtain z s t
      where candidate: "degree10_complete_pair Wall3 p z s t" by blast
    have sig: "?e \<noteq> 0" by simp
    have cb: "root_ok 8 (smul ?e B) (fst (source_box Wall3)) (snd (source_box Wall3)) True"
      using checked_B_source_boxes(3) by (simp only: smul_unit)
    note source = complete_pair_coordinates[OF candidate checked_endpoint_boxes(5) cb sig wall_order(3)]
    from candidate have t: "7021/31250 \<le> snd t" "snd t \<le> 22467201/100000000"
      unfolding degree10_complete_pair_def target_box.simps by auto
    have far: "(22467201/100000000::real) \<le> 63966519/62500000" by eval
    have tt: "snd t \<le> 63966519/62500000" by (rule order_trans[OF t(2) far])
    have B: "0 < pev (smul ?e B) (snd t)"
      using pos_on_sound[OF target_geometry(6) t] by (simp only: smul_unit)
    note slopes = normalized_pair_couplings[OF candidate pocket_signs(1) source(1,4)
      pos_on_sound[OF target_geometry(9) t(1) tt] B pos_on_sound[OF target_geometry(3) t]]
    show ?thesis
      apply (rule unique_degree10_parameter_from_reference[OF candidate reference(1) pocket_signs(1)
         checked_endpoint_boxes(5,6)])
        apply (rule wall3_complete_pair_strip[OF candidate])
      using reference(2,3) slopes source(5) by simp_all
  qed
  from L unique show ?thesis by blast
qed


definition globally_checked_wall where
  "globally_checked_wall i l u gap \<longleftrightarrow>
    (\<exists>L d. l < L \<and> L < u \<and> degree10_connection i L \<and> gap L = 0 \<and>
      0 < d \<and> (gap has_real_derivative d) (at L) \<and>
      (\<forall>p. degree10_connection i p \<longleftrightarrow> p = L))"

lemma upgrade_checked_wall:
  assumes "checked_wall i a l u b gap"
    and "\<exists>L. l < L \<and> L < u \<and> degree10_connection i L \<and>
          (\<forall>p. degree10_connection i p \<longrightarrow> p = L)"
  shows "globally_checked_wall i l u gap"
  using assms unfolding globally_checked_wall_def checked_wall_def by metis

theorem degree10_global_six_pair_classification:
  "case i of
     Wall1 \<Rightarrow> globally_checked_wall Wall1
       (scale1 * Pocket3_D10_Wall.lower) (scale1 * Pocket3_D10_Wall.upper)
       Pocket3_D10_Original_Wall.signed_gap
   | Wall2 \<Rightarrow> globally_checked_wall Wall2
       (scale2 * Pocket3_D10_Second_Wall.lower) (scale2 * Pocket3_D10_Second_Wall.upper)
       Pocket3_D10_Second_Original_Wall.signed_gap
   | Wall3 \<Rightarrow> globally_checked_wall Wall3
       (scale3 * Pocket3_D10_Third_Wall.lower) (scale3 * Pocket3_D10_Third_Wall.upper)
       Pocket3_D10_Third_Original_Wall.signed_gap
   | _ \<Rightarrow> (\<forall>p. \<not> degree10_connection i p)"
proof (cases i)
  case Wall1
  show ?thesis unfolding Wall1 degree10_pair.case
    by (rule upgrade_checked_wall[OF wall1 wall1_globally_unique])
next
  case Wall2
  show ?thesis unfolding Wall2 degree10_pair.case
    by (rule upgrade_checked_wall[OF wall2 wall2_globally_unique])
next
  case Wall3
  show ?thesis unfolding Wall3 degree10_pair.case
    by (rule upgrade_checked_wall[OF wall3 wall3_globally_unique])
next
  case Excluded1
  show ?thesis unfolding Excluded1 degree10_pair.case by (rule allI excluded1)+
next
  case Excluded2
  show ?thesis unfolding Excluded2 degree10_pair.case by (rule allI excluded2)+
next
  case Excluded3
  show ?thesis unfolding Excluded3 degree10_pair.case by (rule allI excluded3)+
qed

end
