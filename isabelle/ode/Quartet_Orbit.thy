theory Quartet_Orbit
  imports Saddle_Shooting Spong_Uphill.Quartet_Launch
begin

theorem quartet_oriented_orbit:
  "\<exists>a b. quartet.orbit_on UNIV a b \<and>
    ((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_source) at_bot \<and>
    (\<forall>t. quartet.Fa (a t) (b t) \<noteq> 0 \<or> quartet.Fb (a t) (b t) \<noteq> 0) \<and>
    eventually (\<lambda>t. snd quartet_source < b t) at_bot"
proof -
  let ?q = "quartet_source"
  let ?L = "\<lambda>z. quartet.L (fst z) (snd z)"
  let ?bs = "snd ?q"
  let ?F = "model.gradient_flow_field quartet_A quartet_B"
  let ?flow = "ll_on_open.flow UNIV (\<lambda>_. ?F) UNIV 0"
  let ?ivl = "ll_on_open.existence_ivl UNIV (\<lambda>_. ?F) UNIV"
  let ?R = "{z. launch_margin z \<le> 0}"
  let ?K = "{z\<in>?R. ?bs \<le> snd z \<and> ?L z \<le> ?L ?q}"
  let ?E = "edge_point c2 c3 ` {0..1}"
  have E: "compact ?E" by (intro compact_continuous_image compact_Icc) (auto simp: edge_point_def intro!: continuous_intros)
  have no: "?q \<notin> ?E"
  proof
    assume "?q \<in> ?E"
    then obtain r where qp: "?q = edge_point c2 c3 r" by blast
    have "line_side c2 c3 ?q = 0" unfolding qp line_side_affine
      by (simp add: line_side_def algebra_simps)
    with quartet_source_inside show False by (auto simp: launch_margin_def)
  qed
  have K: "compact ?K"
  proof -
    have Cb: "closed {z. ?bs \<le> snd z}" by (intro closed_Collect_le continuous_intros)
    have Cl: "closed (?L -` {.. ?L ?q} \<inter> ?R)"
      by (rule closed_vimage_Int[OF closed_atMost quartet.field_continuity(1)
        compact_imp_closed[OF launch_region_compact]])
    have "?K = (?R \<inter> {z. ?bs \<le> snd z}) \<inter> (?L -` {.. ?L ?q} \<inter> ?R)" by auto
    then show ?thesis using compact_Int_closed[OF compact_Int_closed[OF launch_region_compact Cb] Cl] by simp
  qed
  have Fq: "?F ?q = 0"
    using quartet_source_correct by (simp add: model.gradient_flow_field_def zero_prod_def)
  from quartet_seeds obtain x where x: "(x \<longlonglongrightarrow> ?q)"
    and seeds: "\<And>n. launch_margin (x n) < 0" "\<And>n. ?bs < snd (x n)" "\<And>n. ?L (x n) < ?L ?q"
    by blast
  have all_forward: "{0..} \<subseteq> ?ivl 0 z" for z
    by (rule model.gradient_flow_forward_complete[OF quartet_loss_nonnegative])
  have exits: "\<exists>t. 0 \<le> t \<and> ?flow (x n) t \<in> ?E \<and> (\<forall>s\<in>{0..t}. ?flow (x n) s \<in> ?K)" for n
  proof -
    let ?a = "\<lambda>t. fst (?flow (x n) t)"
    let ?b = "\<lambda>t. snd (?flow (x n) t)"
    have orb: "quartet.orbit_on {0..} ?a ?b" by (rule model.gradient_flow_orbit[OF all_forward])
    have init: "?flow (x n) 0 = x n" by (rule model.gradient_flow_initial)
    have inside: "launch_margin (?a 0,?b 0) < 0" "?bs < ?b 0"
      "?L (?flow (x n) 0) < ?L ?q" using seeds(1,2,3)[of n] by (simp_all add: init)
    from quartet_launch_from_inside[OF orb inside] obtain t r where t: "0 \<le> t" and r: "r \<in> {0..1}" "?flow (x n) t = edge_point c2 c3 r"
      and region: "\<forall>s\<in>{0..t}. launch_margin (?flow (x n) s) \<le> 0 \<and> ?bs < ?b s"
      by (simp only: prod.collapse) blast
    have inK: "?flow (x n) s \<in> ?K" if s: "s \<in> {0..t}" for s
    proof -
      have "0 \<le> s" using s by simp
      then have "?L (?flow (x n) s) \<le> ?L (x n)"
        using quartet.loss_nonincreasing[OF orb order_refl] by (simp add: init)
      with seeds(3)[of n] bspec[OF region s] show ?thesis by auto
    qed
    show ?thesis using t r inK by blast
  qed
  let ?T = "\<lambda>n. SOME t. 0 \<le> t \<and> ?flow (x n) t \<in> ?E \<and>
    (\<forall>s\<in>{0..t}. ?flow (x n) s \<in> ?K)"
  have chosen: "0 \<le> ?T n \<and> ?flow (x n) (?T n) \<in> ?E \<and>
    (\<forall>s\<in>{0..?T n}. ?flow (x n) s \<in> ?K)" for n
    by (rule someI_ex[OF exits])
  have T: "0 \<le> ?T n" "?flow (x n) (?T n) \<in> ?E" for n
    using chosen[of n] by blast+
  have stay: "?flow (x n) s \<in> ?K" if "s \<in> {0..?T n}" for n s
    using chosen[of n] that by blast
  obtain p where p: "p \<in> ?E" and all: "?ivl 0 p = UNIV"
    and past: "\<And>t. t \<le> 0 \<Longrightarrow> ?flow p t \<in> ?K"
    using model.gradient_compact_shooting[OF quartet_loss_nonnegative K E no x Fq T(1) T(2) stay]
    by blast
  let ?a = "\<lambda>t. fst (?flow p t)"
  let ?b = "\<lambda>t. snd (?flow p t)"
  have orbit: "quartet.orbit_on UNIV ?a ?b"
    by (rule model.gradient_flow_orbit) (simp add: all)
  have unique: "z = ?q" if "z \<in> ?K" "quartet.Fa (fst z) (snd z) = 0" "quartet.Fb (fst z) (snd z) = 0" for z
    using that launch_stationary[of "fst z" "snd z"] by auto
  have left: "quartet.orbit_on {..0} ?a ?b" by (rule quartet.orbit_on_subset[OF orbit]) simp
  have limit: "(?flow p \<longlongrightarrow> ?q) at_bot"
    using quartet.compact_backward_limit[OF left K, of ?q] past unique by simp
  have p0: "?F p \<noteq> 0"
  proof
    assume fp: "?F p = 0"
    have eq: "?flow p = (\<lambda>_. p)"
      by (intro ext model.gradient_flow_stationary[OF fp])
    from limit[unfolded eq] have "((\<lambda>t :: real. p) \<longlongrightarrow> ?q) at_bot" .
    from tendsto_unique[OF _ tendsto_const this] have "p = ?q" by simp
    with p no show False by simp
  qed
  have moving: "quartet.Fa (?a t) (?b t) \<noteq> 0 \<or> quartet.Fb (?a t) (?b t) \<noteq> 0" for t
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have f0: "?F (?flow p t) = 0"
      by (simp add: model.gradient_flow_field_def zero_prod_def)
    have "?flow (?flow p t) (-t) = ?flow p (t + (-t))"
      by (rule model.gradient_flow_rebase) (simp_all add: all)
    moreover have "?flow (?flow p t) (-t) = ?flow p t"
      by (rule model.gradient_flow_stationary[OF f0])
    ultimately have "?flow p t = p" by (simp add: model.gradient_flow_initial)
    with f0 p0 show False by simp
  qed
  have oriented: "eventually (\<lambda>t. ?bs < ?b t) at_bot"
    unfolding eventually_at_bot_linorder
  proof (intro exI[of _ 0] allI impI)
    fix t :: real assume t: "t \<le> 0"
    from past[OF t] have b: "?bs \<le> ?b t" and low: "?L (?flow p t) \<le> ?L ?q" by auto
    show "?bs < ?b t"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      with b have eq: "?b t = ?bs" by simp
      let ?u = "quartet_C - (pev quartet_B ?bs)^2 / pev quartet_A ?bs"
      have A: "0 < pev quartet_A ?bs" by (rule quartet_positive_A)
      have Ls: "?L ?q = ?u"
        using quartet.backbone_loss[OF less_imp_neq[OF A, symmetric], of "fst ?q"]
        unfolding quartet_source_backbone by simp
      have L: "?L (?flow p t) = ?u + pev quartet_A ?bs * (?a t - quartet.a_star ?bs)^2"
        unfolding eq by (rule quartet.backbone_loss[OF less_imp_neq[OF A, symmetric]])
      have ae: "?a t = quartet.a_star ?bs"
      proof (rule ccontr)
        assume "?a t \<noteq> quartet.a_star ?bs"
        then have "0 < (?a t - quartet.a_star ?bs)^2" by simp
        then have "0 < pev quartet_A ?bs * (?a t - quartet.a_star ?bs)^2"
          by (rule mult_pos_pos[OF A])
        with L Ls low show False by linarith
      qed
      from ae eq quartet_source_backbone have "?flow p t = ?q" by (metis prod.collapse)
      with quartet_source_correct moving[of t] show False by simp
    qed
  qed
  show ?thesis
    by (intro exI[of _ ?a] exI[of _ ?b] conjI allI; (use orbit limit moving oriented in simp))
qed

end
