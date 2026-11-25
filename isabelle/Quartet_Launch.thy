theory Quartet_Launch
  imports Quartet_Capture
begin

type_synonym point2 = "real \<times> real"

definition line_side :: "point2 \<Rightarrow> point2 \<Rightarrow> point2 \<Rightarrow> real" where
  "line_side u v p = (fst v - fst u)*(snd p - snd u) - (snd v - snd u)*(fst p - fst u)"

definition edge_point :: "point2 \<Rightarrow> point2 \<Rightarrow> real \<Rightarrow> point2" where
  "edge_point u v r = (fst u + r*(fst v - fst u), snd u + r*(snd v - snd u))"

lemma line_side_affine:
  "line_side x y (edge_point u v r) = (1-r)*line_side x y u + r*line_side x y v"
  by (simp add: line_side_def edge_point_def algebra_simps)

lemma line_side_segment:
  assumes side: "line_side u v p = 0" "line_side x u p \<le> 0" "line_side v y p \<le> 0"
    and convex: "line_side x u v < 0" "line_side v y u < 0" and dx: "fst u \<noteq> fst v"
  obtains r where "0 \<le> r" "r \<le> 1" "p = edge_point u v r"
proof -
  define r where "r = (fst p - fst u) / (fst v - fst u)"
  have p: "p = edge_point u v r"
    using dx side(1) unfolding r_def by (cases p) (auto simp: line_side_def edge_point_def field_simps)
  have "r * line_side x u v \<le> 0" using side(2) unfolding p line_side_affine
    by (simp add: line_side_def)
  with convex have r0: "0 \<le> r" by (simp add: mult_le_0_iff)
  have "(1-r) * line_side v y u \<le> 0" using side(3) unfolding p line_side_affine
    by (simp add: line_side_def)
  with convex have r1: "r \<le> 1" by (simp add: mult_le_0_iff)
  show thesis by (rule that[OF r0 r1 p])
qed

lemma line_side_inward:
  assumes orb: "quartet.orbit_on {s..} a b"
    and field: "(fst v-fst u)*quartet.Fb (a t) (b t) -
      (snd v-snd u)*quartet.Fa (a t) (b t) < 0"
    and t: "s < t"
    and side: "\<And>r. s < r \<Longrightarrow> r < t \<Longrightarrow> line_side u v (a r,b r) \<le> line_side u v (a t,b t)"
  shows False
proof -
  from orb t have da: "(a has_real_derivative quartet.Fa (a t) (b t)) (at t)"
    and db: "(b has_real_derivative quartet.Fb (a t) (b t)) (at t)"
    by (auto simp: quartet.orbit_on_def quartet.Fa_def quartet.Fb_def intro: less_imp_le)
  have "((\<lambda>r. line_side u v (a r,b r)) has_real_derivative
      (fst v-fst u)*quartet.Fb (a t) (b t) - (snd v-snd u)*quartet.Fa (a t) (b t)) (at t)"
    using da db unfolding line_side_def by (auto intro!: derivative_eq_intros)
  from deriv_nonneg_left[OF this t side] field show False by simp
qed

definition c0 :: point2 where
  "c0 = (2258493082376493/2251799813685248, -1744846956864305/2251799813685248)"

definition c1 :: point2 where
  "c1 = (8728097182736035/9007199254740992, -206593097256117/281474976710656)"

definition c2 :: point2 where
  "c2 = (2885255887965201/2251799813685248, -267219868532677/562949953421312)"

definition c3 :: point2 where
  "c3 = (2961724674657685/2251799813685248, -1160981652946077/2251799813685248)"

definition launch_margin :: "point2 \<Rightarrow> real" where
  "launch_margin z = max (max (line_side c0 c1 z) (line_side c1 c2 z))
    (max (line_side c2 c3 z) (line_side c3 c0 z))"

lemma launch_margin_nonpos:
  "launch_margin z \<le> 0 \<longleftrightarrow> line_side c0 c1 z \<le> 0 \<and> line_side c1 c2 z \<le> 0 \<and>
     line_side c2 c3 z \<le> 0 \<and> line_side c3 c0 z \<le> 0"
  by (auto simp: launch_margin_def max_def)

lemma launch_region_bounds:
  assumes "launch_margin (x,y) \<le> 0"
  shows "0 \<le> x \<and> x \<le> 2 \<and> -1 \<le> y \<and> y \<le> -2/5"
  using assms unfolding launch_margin_nonpos line_side_def c0_def c1_def c2_def c3_def
  by (simp add: field_simps algebra_simps; intro conjI; linarith)

lemma launch_region_compact: "compact {z. launch_margin z \<le> 0}"
proof -
  have cl: "closed {z. launch_margin z \<le> 0}"
    unfolding launch_margin_def line_side_def by (intro closed_Collect_le continuous_intros)
  have "{z. launch_margin z \<le> 0} \<subseteq> {0..2} \<times> {-1..-2/5}"
    using launch_region_bounds[of "fst _" "snd _"] by force
  then have "{z. launch_margin z \<le> 0} = ({0..2} \<times> {-1..-2/5}) \<inter> {z. launch_margin z \<le> 0}" by blast
  then show ?thesis using compact_Int_closed[OF compact_Times[OF compact_Icc compact_Icc] cl,
    of "0::real" 2 "-1::real" "-2/5"] by simp
qed

lemma launch_segment0:
  assumes region: "launch_margin z \<le> 0" and side: "line_side c0 c1 z = 0"
  shows "\<exists>r\<in>{0..1}. z = edge_point c0 c1 r"
proof -
  have checks: "line_side c3 c0 c1 < 0" "line_side c1 c2 c0 < 0"
    "fst c0 \<noteq> fst c1" by eval+
  have sides: "line_side c3 c0 z \<le> 0" "line_side c1 c2 z \<le> 0"
    using region by (simp_all add: launch_margin_nonpos)
  show ?thesis by (rule line_side_segment[OF side sides checks]) auto
qed

lemma launch_segment1:
  assumes region: "launch_margin z \<le> 0" and side: "line_side c1 c2 z = 0"
  shows "\<exists>r\<in>{0..1}. z = edge_point c1 c2 r"
proof -
  have checks: "line_side c0 c1 c2 < 0" "line_side c2 c3 c1 < 0"
    "fst c1 \<noteq> fst c2" by eval+
  have sides: "line_side c0 c1 z \<le> 0" "line_side c2 c3 z \<le> 0"
    using region by (simp_all add: launch_margin_nonpos)
  show ?thesis by (rule line_side_segment[OF side sides checks]) auto
qed

lemma launch_segment2:
  assumes region: "launch_margin z \<le> 0" and side: "line_side c2 c3 z = 0"
  shows "\<exists>r\<in>{0..1}. z = edge_point c2 c3 r"
proof -
  have checks: "line_side c1 c2 c3 < 0" "line_side c3 c0 c2 < 0"
    "fst c2 \<noteq> fst c3" by eval+
  have sides: "line_side c1 c2 z \<le> 0" "line_side c3 c0 z \<le> 0"
    using region by (simp_all add: launch_margin_nonpos)
  show ?thesis by (rule line_side_segment[OF side sides checks]) auto
qed

lemma launch_segment3:
  assumes region: "launch_margin z \<le> 0" and side: "line_side c3 c0 z = 0"
  shows "\<exists>r\<in>{0..1}. z = edge_point c3 c0 r"
proof -
  have checks: "line_side c2 c3 c0 < 0" "line_side c0 c1 c3 < 0"
    "fst c3 \<noteq> fst c0" by eval+
  have sides: "line_side c2 c3 z \<le> 0" "line_side c0 c1 z \<le> 0"
    using region by (simp_all add: launch_margin_nonpos)
  show ?thesis by (rule line_side_segment[OF side sides checks]) auto
qed

definition edge_inward_ok where
  "edge_inward_ok u v = (let p = [fst u, fst v - fst u]; q = [snd u, snd v - snd u]
    in pos01 10 (smul (-1) (crs_p quartet_A quartet_B p q)))"

lemma edge_inward_sound:
  assumes "edge_inward_ok u v" "r \<in> {0..1}" "z = edge_point u v r"
  shows "(fst v - fst u) * quartet.Fb (fst z) (snd z) -
    (snd v - snd u) * quartet.Fa (fst z) (snd z) < 0"
  using pos01_sound[of 10 "smul (-1) (crs_p quartet_A quartet_B
       [fst u, fst v - fst u] [snd u, snd v - snd u])" r] assms
  by (simp add: edge_inward_ok_def edge_point_def quartet.crs_ev algebra_simps)

lemma launch_inward: "edge_inward_ok c1 c2" "edge_inward_ok c3 c0"
  by eval+

abbreviation "quartet_saddle z \<equiv>
  (-63/100 < snd z \<and> snd z < -62/100 \<and>
    quartet.Fa (fst z) (snd z) = 0 \<and> quartet.Fb (fst z) (snd z) = 0)"

definition quartet_source :: point2 where
  "quartet_source = (THE z. quartet_saddle z)"

lemma quartet_saddle_unique: "\<exists>!z. quartet_saddle z"
  using quartet_unique_critical[of "-63/100" "-62/100" False] by simp

lemma quartet_source_correct: "quartet_saddle quartet_source"
  unfolding quartet_source_def by (rule theI'[OF quartet_saddle_unique])

lemma launch_stationary:
  assumes "launch_margin (x,y) \<le> 0" "quartet.Fa x y = 0" "quartet.Fb x y = 0"
  shows "(x,y) = quartet_source"
proof -
  have bounds: "-1 \<le> y" "y \<le> -2/5" using launch_region_bounds[OF assms(1)] by auto
  have "\<exists>(s,t,up)\<in>set [(-63/100,-62/100,False),(31/100,32/100,True),
     (63/100,64/100,False),(184/100,185/100,True)]. s < y \<and> y < t"
    using quartet_inventory(2)[of x y] assms(2,3) by blast
  then have "-63/100 < y \<and> y < -62/100" using bounds by (auto; linarith)
  then have "quartet_saddle (x,y)" using assms by simp
  then show ?thesis unfolding quartet_source_def by (rule the1_equality[OF quartet_saddle_unique, symmetric])
qed

definition backbone_side_p where
  "backbone_side_p u v = psub
    (smul (fst v-fst u) (pmul quartet_A [-snd u,1]))
    (smul (snd v-snd u) (psub quartet_B (smul (fst u) quartet_A)))"

lemma backbone_side_ev:
  "pev (backbone_side_p u v) b =
    pev quartet_A b * line_side u v (quartet.a_star b,b)"
  using quartet_positive_A[of b]
  by (simp add: backbone_side_p_def line_side_def quartet.a_star_def field_simps)

lemma source_inside_checks:
  "neg_on 10 (backbone_side_p c0 c1) (-63/100) (-62/100)"
  "neg_on 10 (backbone_side_p c1 c2) (-63/100) (-62/100)"
  "neg_on 10 (backbone_side_p c2 c3) (-63/100) (-62/100)"
  "neg_on 10 (backbone_side_p c3 c0) (-63/100) (-62/100)"
  by eval+

lemma quartet_source_backbone:
  "fst quartet_source = quartet.a_star (snd quartet_source)"
  using quartet_source_correct quartet.critical_iff[of "snd quartet_source" "fst quartet_source"]
    quartet_positive_A[of "snd quartet_source"] by auto

lemma quartet_source_inside: "launch_margin quartet_source < 0"
proof -
  have b: "-63/100 \<le> snd quartet_source" "snd quartet_source \<le> -62/100"
    using quartet_source_correct by auto
  have eq: "quartet_source = (quartet.a_star (snd quartet_source),snd quartet_source)"
    by (metis prod.collapse quartet_source_backbone)
  have pos: "0 < pev quartet_A (snd quartet_source)" by (rule quartet_positive_A)
  have "line_side c0 c1 quartet_source < 0" "line_side c1 c2 quartet_source < 0"
    "line_side c2 c3 quartet_source < 0" "line_side c3 c0 quartet_source < 0"
    using neg_on_sound[OF source_inside_checks(1) b] neg_on_sound[OF source_inside_checks(2) b]
      neg_on_sound[OF source_inside_checks(3) b] neg_on_sound[OF source_inside_checks(4) b] pos
    unfolding backbone_side_ev by (auto simp: mult_less_0_iff eq[symmetric])
  then show ?thesis by (simp add: launch_margin_def)
qed

lemma launch_cont: "continuous_on S launch_margin"
  unfolding launch_margin_def line_side_def by (intro continuous_intros)

text \<open>
  Points just to the right of the saddle on the backbone lie strictly below
  the saddle loss. They give starting points for a limiting-orbit argument.
\<close>

lemma quartet_right_backbone_below:
  assumes y: "snd quartet_source < y" "y < -62/100"
  shows "quartet.L (quartet.a_star y) y < quartet.L (fst quartet_source) (snd quartet_source)"
proof -
  let ?b = "snd quartet_source"
  let ?H = "bn_p quartet_A quartet_B"
  let ?u = "\<lambda>x. quartet_C - (pev quartet_B x)^2 / pev quartet_A x"
  have A: "\<And>b. pev quartet_A b \<noteq> 0" by (rule less_imp_neq[OF quartet_positive_A, symmetric])
  have root: "pev ?H ?b = 0"
    using quartet.critical_iff[OF A, of "fst quartet_source"] quartet_source_correct by blast
  have deriv: "pev (pder ?H) x < 0" if "?b \<le> x" "x \<le> y" for x
  proof -
    have member: "(-63/100,-62/100,False) \<in> set (root_intervals (-4) quartet_cells)"
      by (simp add: quartet_intervals)
    have "-63/100 \<le> x" "x \<le> -62/100" using that y quartet_source_correct by auto
    then show ?thesis using inventory_sound(3)[OF quartet_check member] by auto
  qed
  have neg: "pev ?H x < 0" if "?b < x" "x < y" for x
  proof -
    have "pev ?H x < pev ?H ?b"
    proof (rule DERIV_neg_imp_decreasing[OF that(1)])
      fix s assume "?b \<le> s" "s \<le> x"
      then have "pev (pder ?H) s < 0" using that by (intro deriv) auto
      moreover have "(pev ?H has_real_derivative pev (pder ?H) s) (at s)" by (rule pev_pder)
      ultimately show "\<exists>r. (pev ?H has_real_derivative r) (at s) \<and> r < 0" by blast
    qed
    then show ?thesis using root by simp
  qed
  have du: "(?u has_real_derivative pev ?H x / (pev quartet_A x)^2) (at x)" for x
    by (rule quartet.backbone_derivative[OF A])
  have "?u y < ?u ?b"
  proof (rule DERIV_neg_imp_decreasing_open[OF y(1)])
    fix x assume "?b < x" "x < y"
    from neg[OF this] A[of x] have "pev ?H x / (pev quartet_A x)^2 < 0"
      by (intro divide_neg_pos) simp_all
    with du[of x] show "\<exists>r. (?u has_real_derivative r) (at x) \<and> r < 0" by blast
  next
    show "continuous_on {?b..y} ?u"
      by (intro continuous_at_imp_continuous_on ballI DERIV_isCont[OF du])
  qed
  then show ?thesis using quartet.backbone_loss[OF A] quartet_source_backbone by simp
qed

lemma quartet_seeds:
  "\<exists>z::nat \<Rightarrow> point2. (z \<longlonglongrightarrow> quartet_source) \<and>
    (\<forall>n. launch_margin (z n) < 0 \<and> snd quartet_source < snd (z n) \<and>
      quartet.L (fst (z n)) (snd (z n)) < quartet.L (fst quartet_source) (snd quartet_source))"
proof -
  let ?b = "snd quartet_source"
  let ?x = "\<lambda>n. ?b + inverse (real (Suc n))"
  let ?z = "\<lambda>n. (quartet.a_star (?x n),?x n)"
  have x: "?x \<longlonglongrightarrow> ?b" by (rule LIMSEQ_inverse_real_of_nat_add)
  have z: "?z \<longlonglongrightarrow> quartet_source"
  proof -
    have [tendsto_intros]: "((\<lambda>n. pev p (?x n)) \<longlonglongrightarrow> pev p ?b)" for p
      by (rule isCont_tendsto_compose[OF pev_cont x])
    have nz: "pev quartet_A ?b \<noteq> 0" by (rule less_imp_neq[OF quartet_positive_A, symmetric])
    have "?z \<longlonglongrightarrow> (quartet.a_star ?b,?b)"
      unfolding quartet.a_star_def by (intro tendsto_intros x nz)
    then show ?thesis using quartet_source_backbone by (metis prod.collapse)
  qed
  have h: "((\<lambda>n. launch_margin (?z n)) \<longlonglongrightarrow> launch_margin quartet_source)"
    by (rule continuous_on_tendsto_compose[OF launch_cont[of UNIV] z]) simp_all
  have ev: "eventually (\<lambda>n. launch_margin (?z n) < 0 \<and> ?x n < -62/100) sequentially"
    by (rule eventually_conj[OF order_tendstoD(2)[OF h quartet_source_inside] order_tendstoD(2)[OF x]])
      (use quartet_source_correct in blast)
  then obtain N where N: "\<And>n. N \<le> n \<Longrightarrow> launch_margin (?z n) < 0 \<and> ?x n < -62/100"
    by (auto simp: eventually_sequentially)
  let ?p = "\<lambda>n. ?z (n+N)"
  have plim: "?p \<longlonglongrightarrow> quartet_source" using z by (rule LIMSEQ_ignore_initial_segment)
  have "launch_margin (?p n) < 0 \<and> ?b < snd (?p n) \<and>
      quartet.L (fst (?p n)) (snd (?p n)) < quartet.L (fst quartet_source) ?b" for n
    using N[of "n+N"] by (simp add: quartet_right_backbone_below)
  with plim show ?thesis by blast
qed

lemma quartet_launch_from_inside:
  assumes orb: "quartet.orbit_on {s..} a b"
    and s: "launch_margin (a s,b s) < 0" "snd quartet_source < b s"
    and low: "quartet.L (a s) (b s) < quartet.L (fst quartet_source) (snd quartet_source)"
  shows "\<exists>t r. s \<le> t \<and> r \<in> {0..1} \<and> (a t,b t) = edge_point c2 c3 r \<and>
    (\<forall>v\<in>{s..t}. launch_margin (a v,b v) \<le> 0 \<and> snd quartet_source < b v)"
proof -
  let ?z = "\<lambda>t. (a t,b t)"
  let ?L = "\<lambda>z. quartet.L (fst z) (snd z)"
  let ?h = "\<lambda>t. launch_margin (?z t)"
  let ?bs = "snd quartet_source"
  have no_saddle_b: "b t \<noteq> ?bs" if "s \<le> t" for t
  proof
    assume eq: "b t = ?bs"
    have pos: "0 < pev quartet_A ?bs" by (rule quartet_positive_A)
    have nonneg: "0 \<le> pev quartet_A ?bs * (a t - quartet.a_star ?bs)^2" using pos by simp
    let ?u = "quartet_C - (pev quartet_B ?bs)^2 / pev quartet_A ?bs"
    have here: "quartet.L (a t) (?bs) = ?u + pev quartet_A ?bs * (a t - quartet.a_star ?bs)^2"
      by (rule quartet.backbone_loss[OF less_imp_neq[OF pos, symmetric]])
    have source: "?L quartet_source = ?u"
      using quartet.backbone_loss[OF less_imp_neq[OF pos, symmetric], of "fst quartet_source"]
      unfolding quartet_source_backbone by simp
    have "?L (?z t) \<le> ?L (?z s)" using quartet.loss_nonincreasing[OF orb order_refl that] by simp
    then have "quartet.L (a t) (?bs) < ?L quartet_source" using low eq by simp
    with here source nonneg show False by linarith
  qed
  have time: "t \<in> {s..}" if "s \<le> t" for t using that by simp
  have bc: "isCont b t" if "s \<le> t" for t
    by (rule quartet.orbit_continuous(2)[OF orb time[OF that]])
  have cont: "isCont ?h t" if "s \<le> t" for t
    using quartet.orbit_continuous[OF orb time[OF that]]
    unfolding launch_margin_def line_side_def by (intro continuous_intros) simp_all
  have b_gt: "?bs < b t" if "s \<le> t" for t
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have "b t \<le> ?bs" by simp
    with s that bc obtain u where "s \<le> u" "b u = ?bs"
      using IVT2[of b t ?bs s] by force
    with no_saddle_b show False by blast
  qed
  have "\<exists>t\<ge>s. 0 \<le> ?h t"
  proof -
    let ?K = "{z. launch_margin z \<le> 0}"
    let ?D = "{z\<in>?K. ?L z \<le> ?L (?z s)}"
    have cl: "closed (?L -` {.. ?L (?z s)} \<inter> ?K)"
      by (rule closed_vimage_Int[OF closed_atMost quartet.field_continuity(1)
          compact_imp_closed[OF launch_region_compact]])
    have "?D = ?K \<inter> (?L -` {.. ?L (?z s)} \<inter> ?K)" by auto
    then have cp: "compact ?D" using compact_Int_closed[OF launch_region_compact cl] by simp
    have free: "quartet.Fa x y \<noteq> 0 \<or> quartet.Fb x y \<noteq> 0" if xy: "(x,y) \<in> ?D" for x y
    proof (rule ccontr)
      assume "\<not> ?thesis"
      with xy have "(x,y) = quartet_source" by (auto intro: launch_stationary)
      with xy low show False by simp
    qed
    from quartet.compact_no_stay[OF orb cp free] obtain t where t: "s \<le> t" "?z t \<notin> ?D" by blast
    have "?L (?z t) \<le> ?L (?z s)"
      using quartet.loss_nonincreasing[OF orb order_refl t(1)] by simp
    with t have "0 < ?h t" by simp
    with t(1) show ?thesis by (intro exI[of _ t]) simp
  qed
  then obtain t where t: "s \<le> t" "0 \<le> ?h t" by blast
  have hs: "?h s \<le> 0" using s by simp
  from first_hit[OF _ t(1) hs t(2)] cont obtain u where
    u: "s \<le> u" "u \<le> t" "?h u = 0"
    and prev: "\<And>v. s \<le> v \<Longrightarrow> v \<le> u \<Longrightarrow> ?h v \<le> 0" by force
  have su: "s < u" using u s by (auto simp: less_le)
  have region: "launch_margin (?z u) \<le> 0" using u by simp
  have boundary: "line_side c0 c1 (?z u) = 0 \<or> line_side c1 c2 (?z u) = 0 \<or>
     line_side c2 c3 (?z u) = 0 \<or> line_side c3 c0 (?z u) = 0"
    using u(3) by (auto simp: launch_margin_def max_def split: if_splits)
  have not0: "line_side c0 c1 (?z u) \<noteq> 0"
  proof
    assume h: "line_side c0 c1 (?z u) = 0"
    from launch_segment0[OF region h] obtain r where r: "r \<in> {0..1}" "?z u = edge_point c0 c1 r" by blast
    have bu: "b u = snd c0 + r*(snd c1 - snd c0)"
      using arg_cong[OF r(2), of snd] by (simp add: edge_point_def)
    have "b u < -63/100" using r(1) bu
      by (simp add: c0_def c1_def field_simps algebra_simps; linarith)
    moreover have "-63/100 < ?bs" using quartet_source_correct by blast
    ultimately show False using b_gt[OF u(1)] by linarith
  qed
  have sides: "line_side c1 c2 (?z u) \<noteq> 0" "line_side c3 c0 (?z u) \<noteq> 0"
  proof -
    have inward: "line_side x y (?z u) \<noteq> 0" if
      first: "line_side x y (?z u) = 0 \<Longrightarrow> \<exists>r\<in>{0..1}. ?z u = edge_point x y r"
      and ok: "edge_inward_ok x y"
      and face: "\<And>z. launch_margin z \<le> 0 \<Longrightarrow> line_side x y z \<le> 0" for x y
    proof
      assume zero: "line_side x y (?z u) = 0"
      from first[OF zero] obtain r where r: "r \<in> {0..1}" "?z u = edge_point x y r" by blast
      from edge_inward_sound[OF ok r] have inward:
        "(fst y-fst x)*quartet.Fb (a u) (b u) - (snd y-snd x)*quartet.Fa (a u) (b u) < 0" by simp
      show False
      proof (rule line_side_inward[OF orb inward su])
        fix v assume "s < v" "v < u"
        then have "line_side x y (?z v) \<le> 0"
          by (intro face prev) auto
        then show "line_side x y (?z v) \<le> line_side x y (?z u)" using zero by simp
      qed
    qed
    show "line_side c1 c2 (?z u) \<noteq> 0" by (rule inward[OF launch_segment1[OF region] launch_inward(1)]) (auto simp: launch_margin_nonpos)
    show "line_side c3 c0 (?z u) \<noteq> 0" by (rule inward[OF launch_segment3[OF region] launch_inward(2)]) (auto simp: launch_margin_nonpos)
  qed
  from boundary not0 sides launch_segment2[OF region]
  obtain r where "r \<in> {0..1}" "?z u = edge_point c2 c3 r" by blast
  with u(1) prev b_gt show ?thesis by (intro exI[of _ u] exI[of _ r]) auto
qed

lemma quartet_launch:
  assumes orb: "quartet.orbit_on UNIV a b"
    and backward: "((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_source) at_bot"
    and moving: "\<And>t. quartet.Fa (a t) (b t) \<noteq> 0 \<or> quartet.Fb (a t) (b t) \<noteq> 0"
    and oriented: "eventually (\<lambda>t. snd quartet_source < b t) at_bot"
  shows "\<exists>t r. r \<in> {0..1} \<and> (a t,b t) = edge_point c2 c3 r"
proof -
  let ?z = "\<lambda>t. (a t,b t)"
  let ?L = "\<lambda>z. quartet.L (fst z) (snd z)"
  let ?h = "\<lambda>t. launch_margin (?z t)"
  let ?bs = "snd quartet_source"
  have LL: "((\<lambda>t. ?L (?z t)) \<longlongrightarrow> ?L quartet_source) at_bot"
    by (rule continuous_on_tendsto_compose[OF quartet.field_continuity(1)[of UNIV] backward]) simp_all
  have H: "(?h \<longlongrightarrow> launch_margin quartet_source) at_bot"
    by (rule continuous_on_tendsto_compose[OF launch_cont[of UNIV] backward]) simp_all
  have decreasing: "?L (?z t) < ?L (?z s)" if "s < t" for s t
  proof (rule DERIV_neg_imp_decreasing[OF that])
    fix x assume "s \<le> x" "x \<le> t"
    let ?speed = "(quartet.Fa (a x) (b x))^2 + (quartet.Fb (a x) (b x))^2"
    have pos: "0 < ?speed"
      using moving[of x] by (auto intro: add_pos_nonneg add_nonneg_pos)
    have rate: "((\<lambda>t. quartet.L (a t) (b t)) has_real_derivative - ?speed) (at x)"
      using quartet.dissipation[OF orb UNIV_I, of x] by (simp add: quartet.Fa_def quartet.Fb_def)
    have neg: "- ?speed < 0" using pos by linarith
    have "\<exists>v. ((\<lambda>t. quartet.L (a t) (b t)) has_real_derivative v) (at x) \<and> v < 0"
      by (rule exI[of _ "- ?speed"], rule conjI[OF rate neg])
    then show "\<exists>v. ((\<lambda>t. ?L (?z t)) has_real_derivative v) (at x) \<and> v < 0" by simp
  qed
  have low: "?L (?z t) < ?L quartet_source" for t
  proof -
    have before: "eventually (\<lambda>u. ?L (?z (t-1)) \<le> ?L (?z u)) at_bot"
      unfolding eventually_at_bot_linorder
    proof (intro exI[of _ "t-1"] allI impI)
      fix u assume u: "u \<le> t-1"
      show "?L (?z (t-1)) \<le> ?L (?z u)"
      proof (cases "u = t-1")
        case False
        with u have "u < t-1" by linarith
        then show ?thesis using decreasing[of u "t-1"] by simp
      qed simp
    qed
    have "?L (?z (t-1)) \<le> ?L quartet_source"
      by (rule tendsto_lowerbound[OF LL before]) simp
    moreover have "?L (?z t) < ?L (?z (t-1))" by (rule decreasing) simp
    ultimately show ?thesis by linarith
  qed
  have early: "eventually (\<lambda>t. ?h t < 0) at_bot"
    by (rule order_tendstoD(2)[OF H quartet_source_inside])
  from eventually_conj[OF early oriented] obtain s where s: "?h s < 0" "?bs < b s"
    by (auto simp: eventually_at_bot_linorder)
  have st: "quartet.orbit_on {s..} a b" by (rule quartet.orbit_on_subset[OF orb]) simp
  from quartet_launch_from_inside[OF st s] low[of s] show ?thesis by auto
qed

end
