theory Pocket3_D10_Endpoint_Isolators
  imports "Pocket3_D10_Classification"
    "Pocket3_D10_Right_Flank"
begin

definition critical_box_ok where
  "critical_box_ok P Q I \<longleftrightarrow>
    (let l = fst I; r = snd I; N = bn_p P Q in
      l < r \<and> pos_on 8 P l r \<and> (root_ok 8 N l r True \<or> root_ok 8 N l r False))"

lemma checked_endpoint_boxes:
  "critical_box_ok A B (source_box Wall1)" "critical_box_ok A B (target_box Wall1)"
  "critical_box_ok A B (source_box Wall2)" "critical_box_ok A B (target_box Wall2)"
  "critical_box_ok A B (source_box Wall3)" "critical_box_ok A B (target_box Wall3)"
  unfolding Pocket3_D10_Barriers.design_A_def Pocket3_D10_Barriers.design_B_def
    Pocket3_D10_Barriers.weight_def Pocket3_D10_Barriers.g_def Pocket3_D10_Barriers.moment_def
    critical_box_ok_def by eval+

lemma checked_B_source_boxes:
  "root_ok 8 (smul (-1) B) (fst (source_box Wall1)) (snd (source_box Wall1)) True"
  "root_ok 8 B (fst (source_box Wall2)) (snd (source_box Wall2)) True"
  "root_ok 8 (smul (-1) B) (fst (source_box Wall3)) (snd (source_box Wall3)) True"
  unfolding Pocket3_D10_Barriers.design_B_def
    Pocket3_D10_Barriers.weight_def Pocket3_D10_Barriers.g_def Pocket3_D10_Barriers.moment_def
  by eval+

lemma checked_box_scaling:
  assumes p: "0 < p" and q: "0 < q"
    and one: "D.gradient_flow_field p s = 0" and two: "D.gradient_flow_field q t = 0"
    and ok: "critical_box_ok A B I"
    and s: "fst I < snd s" "snd s < snd I" and t: "fst I < snd t" "snd t < snd I"
  shows "snd s = snd t" "p * fst s = q * fst t"
proof -
  from ok have lr: "fst I < snd I" and a: "pos_on 8 A (fst I) (snd I)"
    and root: "\<exists>up. root_ok 8 (bn_p A B) (fst I) (snd I) up"
    unfolding critical_box_ok_def Let_def by blast+
  have ns: "pev A (snd s) \<noteq> 0" and nt: "pev A (snd t) \<noteq> 0"
    by (rule less_imp_neq[OF pos_on_sound[OF a less_imp_le[OF s(1)] less_imp_le[OF s(2)]], symmetric],
        rule less_imp_neq[OF pos_on_sound[OF a less_imp_le[OF t(1)] less_imp_le[OF t(2)]], symmetric])
  have stat: "Base.gradient_flow_field (w * fst z, snd z) = 0"
    if w: "0 < w" and st: "D.gradient_flow_field w z = 0" for w z
  proof -
    from st have phys: "wall_F (smul w A) B (fst z) (snd z) = 0"
      "wall_G (smul w A) B (fst z) (snd z) = 0"
      by (simp_all add: D.gradient_flow_field_def zero_prod_def)
    from wall_scale_field[OF w, of A B "w * fst z" "snd z"] phys w
    show ?thesis by (simp add: Base.gradient_flow_field_def zero_prod_def)
  qed
  from Base.critical_iff[OF ns, of "p * fst s"] Base.critical_iff[OF nt, of "q * fst t"]
    stat[OF p one] stat[OF q two]
  have critical:
      "p*fst s = Base.a_star (snd s)" "q*fst t = Base.a_star (snd t)"
      "pev (bn_p A B) (snd s) = 0" "pev (bn_p A B) (snd t) = 0"
    by (simp_all add: Base.gradient_flow_field_def zero_prod_def)
  from root obtain up where "root_ok 8 (bn_p A B) (fst I) (snd I) up" by blast
  from root_ok_sound[OF this lr] s t critical show "snd s = snd t" by blast
  with critical show "p*fst s = q*fst t" by simp
qed

lemma checked_source_coordinates:
  assumes p: "0 < p" and stat: "D.gradient_flow_field p s = 0"
    and ok: "critical_box_ok A B I"
    and root: "root_ok 8 (smul e B) (fst I) (snd I) True" and e: "e \<noteq> 0"
    and s: "fst I < snd s" "snd s < snd I"
  shows "fst s = 0" "pev B (snd s) = 0" "0 < pev A (snd s)" "0 < pev (pder (smul e B)) (snd s)"
proof -
  from ok have lr: "fst I < snd I" and A: "pos_on 8 A (fst I) (snd I)"
    unfolding critical_box_ok_def Let_def by blast+
  from root_ok_sound[OF root lr] obtain r where r: "fst I < r" "r < snd I" "pev (smul e B) r = 0" by blast
  from r(3) e have R: "pev B r = 0" by simp
  have station: "D.gradient_flow_field p (0,r) = 0"
    using R by (simp add: D.gradient_flow_field_def D.Fa_def D.Fb_def zero_prod_def)
  from checked_box_scaling[OF p p stat station ok s] r
  have "snd s = r" "p*fst s = 0" by (simp_all add: r)
  with p R show "fst s = 0" "pev B (snd s) = 0" by simp_all
  show "0 < pev A (snd s)" by (rule pos_on_sound[OF A less_imp_le[OF s(1)] less_imp_le[OF s(2)]])
  show "0 < pev (pder (smul e B)) (snd s)" using root_ok_sound[OF root lr] s by auto
qed

end
