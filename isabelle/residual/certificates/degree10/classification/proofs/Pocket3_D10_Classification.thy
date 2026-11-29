theory Pocket3_D10_Classification
  imports "Spong_Pocket3_D10_Original.Pocket3_D10_Original_Wall"
    "Spong_Pocket3_D10_Second_Original.Pocket3_D10_Second_Original_Wall"
    "Spong_Pocket3_D10_Third_Original.Pocket3_D10_Third_Original_Wall"
    "Spong_Pocket3_D10_Exclusions.Pocket3_D10_Exclusions"
    "Spong_Residual_Replay.Wall_Identity"
begin

datatype degree10_pair = Wall1 | Wall2 | Wall3 | Excluded1 | Excluded2 | Excluded3

fun source_box :: "degree10_pair \<Rightarrow> real \<times> real" where
  "source_box Wall1 = (391/10^8, 392/10^8)"
| "source_box Wall2 = (12509/50000000, 25019/100000000)"
| "source_box Wall3 = (1600117/100000000, 800059/50000000)"
| "source_box Excluded1 = (25018129/100000000000, 2501813/10000000000)"
| "source_box Excluded2 = (160011759/10000000000, 2000147/125000000)"
| "source_box Excluded3 = (5117321519/5000000000, 63966519/62500000)"

fun target_box :: "degree10_pair \<Rightarrow> real \<times> real" where
  "target_box Wall1 = (590/10^7, 591/10^7)"
| "target_box Wall2 = (388379/100000000, 19419/5000000)"
| "target_box Wall3 = (7021/31250, 22467201/100000000)"
| "target_box Excluded1 = (590/10000000, 591/10000000)"
| "target_box Excluded2 = (388379/100000000, 19419/5000000)"
| "target_box Excluded3 = (7021/31250, 22467201/100000000)"

abbreviation A where "A \<equiv> Pocket3_D10_Barriers.design_A"
abbreviation B where "B \<equiv> Pocket3_D10_Barriers.design_B"
abbreviation C where "C \<equiv> Pocket3_D10_Barriers.design_C"

interpretation D: model "smul p A" B C for p .
interpretation Base: model A B C .

definition degree10_connection where
  "degree10_connection i p \<longleftrightarrow>
    0 < p \<and> (\<exists>z s t.
      D.orbit_on p UNIV (\<lambda>u. fst (z u)) (\<lambda>u. snd (z u)) \<and>
      (z \<longlongrightarrow> s) at_bot \<and> (z \<longlongrightarrow> t) at_top \<and>
      D.gradient_flow_field p s = 0 \<and> D.gradient_flow_field p t = 0 \<and>
      D.hessian_det p (fst s) (snd s) < 0 \<and> D.hessian_det p (fst t) (snd t) < 0 \<and>
      fst (source_box i) < snd s \<and> snd s < snd (source_box i) \<and>
      fst (target_box i) < snd t \<and> snd t < snd (target_box i))"

lemma original_coefficients:
  "Pocket3_D10_Original_Wall.design_A = A" "Pocket3_D10_Original_Wall.design_B = B"
  "Pocket3_D10_Original_Wall.design_C = C"
  "Pocket3_D10_Second_Original_Wall.design_A = A" "Pocket3_D10_Second_Original_Wall.design_B = B"
  "Pocket3_D10_Second_Original_Wall.design_C = C"
  "Pocket3_D10_Third_Original_Wall.design_A = A" "Pocket3_D10_Third_Original_Wall.design_B = B"
  "Pocket3_D10_Third_Original_Wall.design_C = C"
  by (simp_all only: Pocket3_D10_Barriers.design_A_def Pocket3_D10_Barriers.design_B_def
    Pocket3_D10_Barriers.design_C_def Pocket3_D10_Barriers.weight_def Pocket3_D10_Barriers.g_def
    Pocket3_D10_Barriers.moment_def
    Pocket3_D10_Original_Wall.design_A_def Pocket3_D10_Original_Wall.design_B_def
    Pocket3_D10_Original_Wall.design_C_def Pocket3_D10_Original_Wall.weight_def
    Pocket3_D10_Original_Wall.g_def Pocket3_D10_Original_Wall.moment_def
    Pocket3_D10_Second_Original_Wall.design_A_def Pocket3_D10_Second_Original_Wall.design_B_def
    Pocket3_D10_Second_Original_Wall.design_C_def Pocket3_D10_Second_Original_Wall.weight_def
    Pocket3_D10_Second_Original_Wall.g_def Pocket3_D10_Second_Original_Wall.moment_def
    Pocket3_D10_Third_Original_Wall.design_A_def Pocket3_D10_Third_Original_Wall.design_B_def
    Pocket3_D10_Third_Original_Wall.design_C_def Pocket3_D10_Third_Original_Wall.weight_def
    Pocket3_D10_Third_Original_Wall.g_def Pocket3_D10_Third_Original_Wall.moment_def)

lemma orbit_is_flow:
  assumes orb: "D.orbit_on p UNIV (\<lambda>u. fst (z u)) (\<lambda>u. snd (z u))"
  shows "D.gradient.existence_ivl p 0 (z 0) = UNIV"
    "D.gradient.flow p 0 (z 0) = z"
proof -
  have der: "(z has_vderiv_on (\<lambda>u. D.gradient_flow_field p (z u))) UNIV"
    unfolding has_vderiv_on_def
  proof (intro ballI)
    fix u :: real
    from orb have da: "((\<lambda>v. fst (z v)) has_real_derivative D.Fa p (fst (z u)) (snd (z u))) (at u)"
      and db: "((\<lambda>v. snd (z v)) has_real_derivative D.Fb p (fst (z u)) (snd (z u))) (at u)"
      by (simp_all add: D.orbit_on_def D.Fa_def D.Fb_def)
    from has_vector_derivative_Pair[OF da[unfolded has_real_derivative_iff_has_vector_derivative]
        db[unfolded has_real_derivative_iff_has_vector_derivative]]
    show "(z has_vector_derivative D.gradient_flow_field p (z u)) (at u within UNIV)"
      by (simp add: D.gradient_flow_field_def)
  qed
  have ivl: "is_interval (UNIV :: real set)" by (auto simp: is_interval_def)
  note flow = D.gradient.maximal_existence_flowI[OF der _ refl ivl, of 0]
  show "D.gradient.existence_ivl p 0 (z 0) = UNIV" using flow(1) by auto
  show "D.gradient.flow p 0 (z 0) = z" using flow(2) by auto
qed

lemma excluded_source_check:
  "wall_unique_critical_ok A B (source_box Excluded1)"
  "wall_unique_critical_ok A B (source_box Excluded2)"
  "wall_unique_critical_ok A B (source_box Excluded3)"
  unfolding Pocket3_D10_Barriers.design_A_def Pocket3_D10_Barriers.design_B_def
    Pocket3_D10_Barriers.weight_def Pocket3_D10_Barriers.g_def Pocket3_D10_Barriers.moment_def
  by eval+

lemma excluded_source_zero:
  fixes orientation :: real
  assumes ok: "wall_unique_critical_ok A B (l,u)"
    and ex: "\<exists>!r. l < r \<and> r < u \<and> pev (smul orientation B) r = 0"
    and orientation: "orientation \<noteq> 0" and positive: "0 < p"
    and s: "l < snd s" "snd s < u" "D.gradient_flow_field p s = 0"
  shows "s = (0,snd s)" "pev B (snd s) = 0"
proof -
  from ex orientation obtain r where r: "l < r" "r < u" "pev B r = 0" by auto
  have stat: "Base.gradient_flow_field (0,r) = 0"
    using r by (simp add: Base.gradient_flow_field_def Base.Fa_def Base.Fb_def zero_prod_def)
  have scaled: "Base.gradient_flow_field (p * fst s, snd s) = 0"
    proof -
    from s(3) have phys: "wall_F (smul p A) B (fst s) (snd s) = 0"
      "wall_G (smul p A) B (fst s) (snd s) = 0"
      by (simp_all add: D.gradient_flow_field_def zero_prod_def)
    from wall_scale_field[OF positive, of A B "p * fst s" "snd s"] phys positive
    show ?thesis by (simp add: Base.gradient_flow_field_def zero_prod_def)
  qed
  from Base.wall_unique_critical_sound[OF ok, of "snd s" "p * fst s" r 0]
    s r stat scaled positive show "s = (0,snd s)" "pev B (snd s) = 0"
    by (auto simp: prod_eq_iff)
qed

lemma no_connection_from_cut:
  assumes ex: "\<And>p z r t. 0 < p \<Longrightarrow>
      fst (source_box i) < r \<Longrightarrow> r < snd (source_box i) \<Longrightarrow> pev B r = 0 \<Longrightarrow>
      {..0} \<subseteq> D.gradient.existence_ivl p 0 z \<Longrightarrow>
      (D.gradient.flow p 0 z \<longlongrightarrow> (0,r)) at_bot \<Longrightarrow> z \<noteq> (0,r) \<Longrightarrow>
      {0..} \<subseteq> D.gradient.existence_ivl p 0 z \<Longrightarrow> t \<le> snd (target_box i) \<Longrightarrow>
      \<not> ((\<lambda>u. snd (D.gradient.flow p 0 z u)) \<longlongrightarrow> t) at_top"
    and source: "\<And>p s. 0 < p \<Longrightarrow> fst (source_box i) < snd s \<Longrightarrow>
      snd s < snd (source_box i) \<Longrightarrow> D.gradient_flow_field p s = 0 \<Longrightarrow>
      s = (0,snd s) \<and> pev B (snd s) = 0"
    and boxes: "snd (target_box i) < fst (source_box i)"
  shows "\<not> degree10_connection i p"
proof
  assume "degree10_connection i p"
  then obtain z s t where p: "0 < p" and orb: "D.orbit_on p UNIV (\<lambda>u. fst (z u)) (\<lambda>u. snd (z u))"
    and lim: "(z \<longlongrightarrow> s) at_bot" "(z \<longlongrightarrow> t) at_top"
    and s: "fst (source_box i) < snd s" "snd s < snd (source_box i)" "D.gradient_flow_field p s = 0"
    and t: "snd t < snd (target_box i)"
    unfolding degree10_connection_def by blast
  note global = orbit_is_flow[OF orb]
  from source[OF p s] have root: "s = (0,snd s)" "pev B (snd s) = 0" by blast+
  have different: "s \<noteq> t" using boxes s t by auto
  have moving: "z 0 \<noteq> (0,snd s)"
  proof
    assume "z 0 = (0,snd s)"
    then have "D.gradient_flow_field p (z 0) = 0" using root(1)[symmetric] s(3) by simp
    then have "z = (\<lambda>_. s)"
      using global(2) root(1) \<open>z 0 = (0,snd s)\<close> D.gradient_flow_stationary by metis
    with lim(2) different show False by (simp add: tendsto_const_iff)
  qed
  have past: "(D.gradient.flow p 0 (z 0) \<longlongrightarrow> (0,snd s)) at_bot"
    using lim(1) global(2) root by metis
  have future: "((\<lambda>u. snd (D.gradient.flow p 0 (z 0) u)) \<longlongrightarrow> snd t) at_top"
    using tendsto_snd[OF lim(2)] by (simp add: global)
  from ex[OF p s(1,2) root(2) _ past moving _ less_imp_le[OF t]] future global(1)
  show False by simp
qed

lemma excluded1:
  "\<not> degree10_connection Excluded1 p"
proof (rule no_connection_from_cut)
  show "\<And>p z r t. 0 < p \<Longrightarrow> fst (source_box Excluded1) < r \<Longrightarrow>
      r < snd (source_box Excluded1) \<Longrightarrow> pev B r = 0 \<Longrightarrow>
      {..0} \<subseteq> D.gradient.existence_ivl p 0 z \<Longrightarrow>
      (D.gradient.flow p 0 z \<longlongrightarrow> (0,r)) at_bot \<Longrightarrow> z \<noteq> (0,r) \<Longrightarrow>
      {0..} \<subseteq> D.gradient.existence_ivl p 0 z \<Longrightarrow> t \<le> snd (target_box Excluded1) \<Longrightarrow>
      \<not> ((\<lambda>u. snd (D.gradient.flow p 0 z u)) \<longlongrightarrow> t) at_top"
    by (simp only: source_box.simps target_box.simps fst_conv snd_conv; rule pocket1_no_connection)
  show "\<And>p s. 0 < p \<Longrightarrow> fst (source_box Excluded1) < snd s \<Longrightarrow>
    snd s < snd (source_box Excluded1) \<Longrightarrow> D.gradient_flow_field p s = 0 \<Longrightarrow>
    s = (0,snd s) \<and> pev B (snd s) = 0"
    using excluded_source_zero[OF excluded_source_check(1)[simplified] pocket1_barrier(1)]
    by simp
  show "snd (target_box Excluded1) < fst (source_box Excluded1)" by eval
qed

lemma excluded2:
  "\<not> degree10_connection Excluded2 p"
proof (rule no_connection_from_cut)
  show "\<And>p z r t. 0 < p \<Longrightarrow> fst (source_box Excluded2) < r \<Longrightarrow>
      r < snd (source_box Excluded2) \<Longrightarrow> pev B r = 0 \<Longrightarrow>
      {..0} \<subseteq> D.gradient.existence_ivl p 0 z \<Longrightarrow>
      (D.gradient.flow p 0 z \<longlongrightarrow> (0,r)) at_bot \<Longrightarrow> z \<noteq> (0,r) \<Longrightarrow>
      {0..} \<subseteq> D.gradient.existence_ivl p 0 z \<Longrightarrow> t \<le> snd (target_box Excluded2) \<Longrightarrow>
      \<not> ((\<lambda>u. snd (D.gradient.flow p 0 z u)) \<longlongrightarrow> t) at_top"
    by (simp only: source_box.simps target_box.simps fst_conv snd_conv; rule pocket2_no_connection)
  show "\<And>p s. 0 < p \<Longrightarrow> fst (source_box Excluded2) < snd s \<Longrightarrow>
    snd s < snd (source_box Excluded2) \<Longrightarrow> D.gradient_flow_field p s = 0 \<Longrightarrow>
    s = (0,snd s) \<and> pev B (snd s) = 0"
    using excluded_source_zero[OF excluded_source_check(2)[simplified] pocket2_barrier(1)]
    by simp
  show "snd (target_box Excluded2) < fst (source_box Excluded2)" by eval
qed

lemma excluded3:
  "\<not> degree10_connection Excluded3 p"
proof (rule no_connection_from_cut)
  show "\<And>p z r t. 0 < p \<Longrightarrow> fst (source_box Excluded3) < r \<Longrightarrow>
      r < snd (source_box Excluded3) \<Longrightarrow> pev B r = 0 \<Longrightarrow>
      {..0} \<subseteq> D.gradient.existence_ivl p 0 z \<Longrightarrow>
      (D.gradient.flow p 0 z \<longlongrightarrow> (0,r)) at_bot \<Longrightarrow> z \<noteq> (0,r) \<Longrightarrow>
      {0..} \<subseteq> D.gradient.existence_ivl p 0 z \<Longrightarrow> t \<le> snd (target_box Excluded3) \<Longrightarrow>
      \<not> ((\<lambda>u. snd (D.gradient.flow p 0 z u)) \<longlongrightarrow> t) at_top"
    by (simp only: source_box.simps target_box.simps fst_conv snd_conv; rule pocket3_no_connection)
  show "\<And>p s. 0 < p \<Longrightarrow> fst (source_box Excluded3) < snd s \<Longrightarrow>
    snd s < snd (source_box Excluded3) \<Longrightarrow> D.gradient_flow_field p s = 0 \<Longrightarrow>
    s = (0,snd s) \<and> pev B (snd s) = 0"
    using excluded_source_zero[OF excluded_source_check(3)[simplified] pocket3_barrier(1)]
    by simp
  show "snd (target_box Excluded3) < fst (source_box Excluded3)" by eval
qed

definition checked_wall where
  "checked_wall i wide_lo narrow_lo narrow_hi wide_hi gap \<longleftrightarrow>
    (\<exists>p D. narrow_lo < p \<and> p < narrow_hi \<and> degree10_connection i p \<and> gap p = 0 \<and>
      0 < D \<and> (gap has_real_derivative D) (at p) \<and>
      (\<forall>q\<in>{wide_lo..wide_hi}. gap q = 0 \<longrightarrow> q = p))"

abbreviation scale1 where "scale1 \<equiv> Pocket3_D10_Original_Wall.k / Pocket3_D10_Original_Wall.h"

lemma wall1:
  "checked_wall Wall1 (scale1 * Pocket3_D10_Wall_Uniform.L)
      (scale1 * Pocket3_D10_Wall.lower) (scale1 * Pocket3_D10_Wall.upper)
      (scale1 * Pocket3_D10_Wall_Uniform.R) Pocket3_D10_Original_Wall.signed_gap"
proof -
  have pos: "0 < scale1 * Pocket3_D10_Wall.lower"
    unfolding Pocket3_D10_Original_Wall.h_def Pocket3_D10_Original_Wall.k_def Pocket3_D10_Wall.lower_def
    by eval
  from Pocket3_D10_Original_Wall.degree10_wall_transverse[unfolded original_coefficients]
  obtain p d z s t where narrow: "scale1 * Pocket3_D10_Wall.lower < p" "p < scale1 * Pocket3_D10_Wall.upper"
    and gap: "Pocket3_D10_Original_Wall.signed_gap p = 0" "0 < d"
      "(Pocket3_D10_Original_Wall.signed_gap has_real_derivative d) (at p)"
      "\<forall>q\<in>{scale1 * Pocket3_D10_Wall_Uniform.L..scale1 * Pocket3_D10_Wall_Uniform.R}.
        Pocket3_D10_Original_Wall.signed_gap q = 0 \<longrightarrow> q = p"
    and orb: "D.orbit_on p UNIV (\<lambda>u. fst (z u)) (\<lambda>u. snd (z u))"
    and lim: "(z \<longlongrightarrow> s) at_bot" "(z \<longlongrightarrow> t) at_top"
    and critical: "D.gradient_flow_field p s = 0" "D.gradient_flow_field p t = 0"
      "D.hessian_det p (fst s) (snd s) < 0" "D.hessian_det p (fst t) (snd t) < 0"
    and boxes: "fst (source_box Wall1) < snd s" "snd s < snd (source_box Wall1)"
       "fst (target_box Wall1) < snd t" "snd t < snd (target_box Wall1)"
    unfolding source_box.simps target_box.simps fst_conv snd_conv by blast
  have p: "0 < p" using pos narrow(1) by (rule less_trans)
  have con: "degree10_connection Wall1 p"
    unfolding degree10_connection_def
    by (intro conjI exI[of _ z] exI[of _ s] exI[of _ t] p orb lim critical boxes)
  show ?thesis unfolding checked_wall_def
    by (intro exI[of _ p] exI[of _ d] conjI narrow con gap)
qed

abbreviation scale2 where "scale2 \<equiv> Pocket3_D10_Second_Original_Wall.k / Pocket3_D10_Second_Original_Wall.h"

lemma wall2:
  "checked_wall Wall2 (scale2 * Pocket3_D10_Second_Wall_Uniform.L)
      (scale2 * Pocket3_D10_Second_Wall.lower) (scale2 * Pocket3_D10_Second_Wall.upper)
      (scale2 * Pocket3_D10_Second_Wall_Uniform.R) Pocket3_D10_Second_Original_Wall.signed_gap"
proof -
  have pos: "0 < scale2 * Pocket3_D10_Second_Wall.lower"
    unfolding Pocket3_D10_Second_Original_Wall.h_def Pocket3_D10_Second_Original_Wall.k_def Pocket3_D10_Second_Wall.lower_def
    by eval
  from Pocket3_D10_Second_Original_Wall.degree10_wall_transverse[unfolded original_coefficients]
  obtain p d z s t where narrow: "scale2 * Pocket3_D10_Second_Wall.lower < p" "p < scale2 * Pocket3_D10_Second_Wall.upper"
    and gap: "Pocket3_D10_Second_Original_Wall.signed_gap p = 0" "0 < d"
      "(Pocket3_D10_Second_Original_Wall.signed_gap has_real_derivative d) (at p)"
      "\<forall>q\<in>{scale2 * Pocket3_D10_Second_Wall_Uniform.L..scale2 * Pocket3_D10_Second_Wall_Uniform.R}.
        Pocket3_D10_Second_Original_Wall.signed_gap q = 0 \<longrightarrow> q = p"
    and orb: "D.orbit_on p UNIV (\<lambda>u. fst (z u)) (\<lambda>u. snd (z u))"
    and lim: "(z \<longlongrightarrow> s) at_bot" "(z \<longlongrightarrow> t) at_top"
    and critical: "D.gradient_flow_field p s = 0" "D.gradient_flow_field p t = 0"
      "D.hessian_det p (fst s) (snd s) < 0" "D.hessian_det p (fst t) (snd t) < 0"
    and boxes: "fst (source_box Wall2) < snd s" "snd s < snd (source_box Wall2)"
       "fst (target_box Wall2) < snd t" "snd t < snd (target_box Wall2)"
    unfolding source_box.simps target_box.simps fst_conv snd_conv by blast
  have p: "0 < p" using pos narrow(1) by (rule less_trans)
  have con: "degree10_connection Wall2 p"
    unfolding degree10_connection_def
    by (intro conjI exI[of _ z] exI[of _ s] exI[of _ t] p orb lim critical boxes)
  show ?thesis unfolding checked_wall_def
    by (intro exI[of _ p] exI[of _ d] conjI narrow con gap)
qed

abbreviation scale3 where "scale3 \<equiv> Pocket3_D10_Third_Original_Wall.k / Pocket3_D10_Third_Original_Wall.h"

lemma wall3:
  "checked_wall Wall3 (scale3 * Pocket3_D10_Third_Wall_Uniform.L)
      (scale3 * Pocket3_D10_Third_Wall.lower) (scale3 * Pocket3_D10_Third_Wall.upper)
      (scale3 * Pocket3_D10_Third_Wall_Uniform.R) Pocket3_D10_Third_Original_Wall.signed_gap"
proof -
  have pos: "0 < scale3 * Pocket3_D10_Third_Wall.lower"
    unfolding Pocket3_D10_Third_Original_Wall.h_def Pocket3_D10_Third_Original_Wall.k_def Pocket3_D10_Third_Wall.lower_def
    by eval
  from Pocket3_D10_Third_Original_Wall.degree10_wall_transverse[unfolded original_coefficients]
  obtain p d z s t where narrow: "scale3 * Pocket3_D10_Third_Wall.lower < p" "p < scale3 * Pocket3_D10_Third_Wall.upper"
    and gap: "Pocket3_D10_Third_Original_Wall.signed_gap p = 0" "0 < d"
      "(Pocket3_D10_Third_Original_Wall.signed_gap has_real_derivative d) (at p)"
      "\<forall>q\<in>{scale3 * Pocket3_D10_Third_Wall_Uniform.L..scale3 * Pocket3_D10_Third_Wall_Uniform.R}.
        Pocket3_D10_Third_Original_Wall.signed_gap q = 0 \<longrightarrow> q = p"
    and orb: "D.orbit_on p UNIV (\<lambda>u. fst (z u)) (\<lambda>u. snd (z u))"
    and lim: "(z \<longlongrightarrow> s) at_bot" "(z \<longlongrightarrow> t) at_top"
    and critical: "D.gradient_flow_field p s = 0" "D.gradient_flow_field p t = 0"
      "D.hessian_det p (fst s) (snd s) < 0" "D.hessian_det p (fst t) (snd t) < 0"
    and boxes: "fst (source_box Wall3) < snd s" "snd s < snd (source_box Wall3)"
       "fst (target_box Wall3) < snd t" "snd t < snd (target_box Wall3)"
    unfolding source_box.simps target_box.simps fst_conv snd_conv by blast
  have p: "0 < p" using pos narrow(1) by (rule less_trans)
  have con: "degree10_connection Wall3 p"
    unfolding degree10_connection_def
    by (intro conjI exI[of _ z] exI[of _ s] exI[of _ t] p orb lim critical boxes)
  show ?thesis unfolding checked_wall_def
    by (intro exI[of _ p] exI[of _ d] conjI narrow con gap)
qed

text \<open>The three wall cases have a transverse connecting orbit in the narrow
  bracket and a unique zero of the checked shooting gap in the wide bracket.
  The other three cases exclude connecting orbits on the full positive axis.\<close>

theorem degree10_six_pair_classification:
  "case i of
     Wall1 \<Rightarrow> checked_wall Wall1 (scale1 * Pocket3_D10_Wall_Uniform.L)
      (scale1 * Pocket3_D10_Wall.lower) (scale1 * Pocket3_D10_Wall.upper)
      (scale1 * Pocket3_D10_Wall_Uniform.R) Pocket3_D10_Original_Wall.signed_gap
   | Wall2 \<Rightarrow> checked_wall Wall2 (scale2 * Pocket3_D10_Second_Wall_Uniform.L)
      (scale2 * Pocket3_D10_Second_Wall.lower) (scale2 * Pocket3_D10_Second_Wall.upper)
      (scale2 * Pocket3_D10_Second_Wall_Uniform.R) Pocket3_D10_Second_Original_Wall.signed_gap
   | Wall3 \<Rightarrow> checked_wall Wall3 (scale3 * Pocket3_D10_Third_Wall_Uniform.L)
      (scale3 * Pocket3_D10_Third_Wall.lower) (scale3 * Pocket3_D10_Third_Wall.upper)
      (scale3 * Pocket3_D10_Third_Wall_Uniform.R) Pocket3_D10_Third_Original_Wall.signed_gap
   | _ \<Rightarrow> (\<forall>p. \<not> degree10_connection i p)"
proof (cases i)
  case Wall1
  show ?thesis unfolding Wall1 degree10_pair.case by (rule wall1)
next
  case Wall2
  show ?thesis unfolding Wall2 degree10_pair.case by (rule wall2)
next
  case Wall3
  show ?thesis unfolding Wall3 degree10_pair.case by (rule wall3)
next
  case Excluded1
  show ?thesis unfolding Excluded1 degree10_pair.case by (rule allI) (rule excluded1)
next
  case Excluded2
  show ?thesis unfolding Excluded2 degree10_pair.case by (rule allI) (rule excluded2)
next
  case Excluded3
  show ?thesis unfolding Excluded3 degree10_pair.case by (rule allI) (rule excluded3)
qed

end
