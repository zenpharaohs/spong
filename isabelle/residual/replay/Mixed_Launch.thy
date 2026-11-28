theory Mixed_Launch
  imports Mixed_Fences Residual_Connection
begin

definition mx_margin where
  "mx_margin v0 v1 v2 v3 z =
    max (max (line_side v0 v1 z) (line_side v1 v2 z))
        (max (line_side v2 v3 z) (line_side v3 v0 z))"

lemma mx_margin_nonpos:
  "mx_margin v0 v1 v2 v3 z \<le> 0 \<longleftrightarrow>
    line_side v0 v1 z \<le> 0 \<and> line_side v1 v2 z \<le> 0 \<and>
    line_side v2 v3 z \<le> 0 \<and> line_side v3 v0 z \<le> 0"
  by (simp add: mx_margin_def)

definition mx_corner_ok where
  "mx_corner_ok x u v y =
    (line_side x u v < 0 \<and> line_side v y u < 0 \<and> fst u \<noteq> fst v)"

lemma mx_launch_segment:
  assumes "mx_corner_ok x u v y" "line_side u v z = 0"
    "line_side x u z \<le> 0" "line_side v y z \<le> 0"
  shows "\<exists>r\<in>{0..1}. z = edge_point u v r"
  using assms unfolding mx_corner_ok_def by (meson atLeastAtMost_iff line_side_segment)

definition mx_edge_in where
  "mx_edge_in A B u v =
    pos01 10 (smul (-1)
      (crs_p A B [fst u,fst v - fst u] [snd u,snd v - snd u]))"

definition mx_source_in where
  "mx_source_in u v l h =
    neg_on 8 [line_side u v (0,0), fst v - fst u] l h"

lemma mx_source_in_sound:
  "mx_source_in u v l h \<Longrightarrow> l \<le> b \<Longrightarrow> b \<le> h \<Longrightarrow> line_side u v (0,b) < 0"
  using neg_on_sound[of 8 "[line_side u v (0,0), fst v - fst u]" l h b]
  by (simp add: mx_source_in_def line_side_def algebra_simps)

context model
begin

lemma mx_edge_inward:
  assumes orb: "orbit_on {s..} a b" and edge: "mx_edge_in pA pB u v"
    and on: "r \<in> {0..1}" "(a t,b t) = edge_point u v r" and t: "s < t"
    and side: "\<And>x. s < x \<Longrightarrow> x < t \<Longrightarrow> line_side u v (a x,b x) \<le> line_side u v (a t,b t)"
  shows False
proof -
  have da: "(a has_real_derivative Fa (a t) (b t)) (at t)"
    and db: "(b has_real_derivative Fb (a t) (b t)) (at t)"
    using orb t by (auto simp: orbit_on_def Fa_def Fb_def intro: less_imp_le)
  have deriv: "((\<lambda>x. line_side u v (a x,b x)) has_real_derivative
    ((fst v - fst u) * Fb (a t) (b t) - (snd v - snd u) * Fa (a t) (b t))) (at t)"
    using da db unfolding line_side_def by (auto intro!: derivative_eq_intros)
  have ck: "pos01 10 (smul (-1) (crs_p pA pB [fst u,fst v - fst u] [snd u,snd v - snd u]))"
    using edge by (simp add: mx_edge_in_def)
  have rr: "0 \<le> r" "r \<le> 1" using on(1) by auto
  note sign0 = pos01_sound[OF ck rr]
  have ax: "a t = fst u + r * (fst v - fst u)" and bx: "b t = snd u + r * (snd v - snd u)"
    using arg_cong[OF on(2), of fst] arg_cong[OF on(2), of snd] by (simp_all add: edge_point_def)
  have sign: "(fst v - fst u) * Fb (a t) (b t) - (snd v - snd u) * Fa (a t) (b t) < 0"
    using sign0 by (simp add: crs_ev ax bx algebra_simps)
  from deriv_nonneg_left[OF deriv t side] sign show False by simp
qed

lemma mx_launch_first_exit:
  assumes orb: "orbit_on {0..} a b"
    and positive: "\<And>b. 0 < pev pA b"
    and source: "pev pB bs = 0"
    and initial: "mx_margin v0 v1 v2 v3 (a 0,b 0) < 0" "bs < b 0" "L (a 0) (b 0) < C"
    and region: "compact {z. mx_margin v0 v1 v2 v3 z \<le> 0}"
    and unique: "\<And>x y. mx_margin v0 v1 v2 v3 (x,y) \<le> 0 \<Longrightarrow>
      Fa x y = 0 \<Longrightarrow> Fb x y = 0 \<Longrightarrow> (x,y) = (0,bs)"
    and side1: "mx_corner_ok v0 v1 v2 v3" "mx_edge_in pA pB v1 v2"
    and opposite: "mx_corner_ok v1 v2 v3 v0" "snd v2 < bs" "snd v3 < bs"
    and side3: "mx_corner_ok v2 v3 v0 v1" "mx_edge_in pA pB v3 v0"
    and exit: "mx_corner_ok v3 v0 v1 v2"
  shows "\<exists>t\<ge>0. mx_on_rung (v0,v1) (a t,b t) \<and>
    (\<forall>v\<in>{0..t}. mx_margin v0 v1 v2 v3 (a v,b v) \<le> 0 \<and> bs < b v)"
proof -
  let ?z = "\<lambda>t. (a t,b t)"
  let ?L = "\<lambda>z. L (fst z) (snd z)"
  let ?h = "\<lambda>t. mx_margin v0 v1 v2 v3 (?z t)"
  have LL: "?L (?z t) \<le> ?L (?z 0)" if "0 \<le> t" for t
    using loss_nonincreasing[OF orb order_refl that] by simp
  have no_bs: "b t \<noteq> bs" if "0 \<le> t" for t
  proof
    assume "b t = bs"
    moreover have "C \<le> L (a t) bs"
      unfolding L_def source using positive[of bs] by (simp add: power2_eq_square mult_nonneg_nonneg)
    ultimately show False using LL[OF that] initial(3) by auto
  qed
  have cont: "isCont b t" "isCont ?h t" if "0 \<le> t" for t
    using orbit_continuous[OF orb, of t] that
    by (simp add: mx_margin_def line_side_def continuous_intros)+
  have b_gt: "bs < b t" if "0 \<le> t" for t
  proof (rule ccontr)
    assume "\<not> ?thesis"
    with initial that cont obtain u where "0 \<le> u" "b u = bs"
      using IVT2[of b t bs 0] by force
    with no_bs show False by blast
  qed
  have "\<exists>t\<ge>0. 0 \<le> ?h t"
  proof -
    let ?R = "{z. mx_margin v0 v1 v2 v3 z \<le> 0}"
    let ?K = "{z\<in>?R. ?L z \<le> ?L (?z 0)}"
    have closed: "closed (?L -` {.. ?L (?z 0)} \<inter> ?R)"
      by (rule closed_vimage_Int[OF closed_atMost field_continuity(1) compact_imp_closed[OF region]])
    have "?K = ?R \<inter> (?L -` {.. ?L (?z 0)} \<inter> ?R)" by auto
    then have cp: "compact ?K" using compact_Int_closed[OF region closed] by simp
    have free: "Fa x y \<noteq> 0 \<or> Fb x y \<noteq> 0" if "(x,y) \<in> ?K" for x y
    proof (rule ccontr)
      assume "\<not> ?thesis"
      with that unique have "(x,y) = (0,bs)" by auto
      with that initial(3) show False by (simp add: L_def)
    qed
    from compact_no_stay[OF orb cp free] obtain t where t: "0 \<le> t" "?z t \<notin> ?K" by blast
    with LL[OF t(1)] show ?thesis by (intro exI[of _ t]) auto
  qed
  then obtain t where t: "0 \<le> t" "0 \<le> ?h t" by blast
  have h0: "?h 0 \<le> 0" using initial by simp
  from first_hit[OF _ t(1) h0 t(2)] cont obtain u where
    u: "0 \<le> u" "u \<le> t" "?h u = 0"
    and prev: "\<And>v. 0 \<le> v \<Longrightarrow> v \<le> u \<Longrightarrow> ?h v \<le> 0" by blast
  have uu: "0 < u" using u initial by (auto simp: less_le)
  have sides: "line_side v0 v1 (?z v) \<le> 0" "line_side v1 v2 (?z v) \<le> 0"
    "line_side v2 v3 (?z v) \<le> 0" "line_side v3 v0 (?z v) \<le> 0"
    if "0 \<le> v" "v \<le> u" for v
    using prev[OF that] by (simp_all add: mx_margin_nonpos)
  have boundary: "line_side v0 v1 (?z u) = 0 \<or> line_side v1 v2 (?z u) = 0 \<or>
    line_side v2 v3 (?z u) = 0 \<or> line_side v3 v0 (?z u) = 0"
    using u(3) by (auto simp: mx_margin_def max_def split: if_splits)
  have mid: "line_side v2 v3 (?z u) \<noteq> 0"
  proof
    assume h: "line_side v2 v3 (?z u) = 0"
    obtain r where r: "0 \<le> r" "r \<le> 1" "b u = (1 - r) * snd v2 + r * snd v3"
      using mx_launch_segment[OF opposite(1) h sides(2,4)[OF u(1) order_refl]]
      by (auto simp: edge_point_def algebra_simps)
    have "b u \<le> max (snd v2) (snd v3)" unfolding r(3)
      by (rule mx_lerp_bounds(2)[OF r(1,2), of "min (snd v2) (snd v3)"]) simp_all
    also have "... < bs" using opposite by simp
    finally have "b u < bs" .
    with b_gt[OF u(1)] show False by simp
  qed
  have side: "line_side x y (?z u) \<noteq> 0"
    if inw: "mx_edge_in pA pB x y"
    and on: "line_side x y (?z u) = 0 \<Longrightarrow> \<exists>r\<in>{0..1}. ?z u = edge_point x y r"
    and before: "\<And>v. 0 \<le> v \<Longrightarrow> v \<le> u \<Longrightarrow> line_side x y (?z v) \<le> 0" for x y
  proof
    assume h: "line_side x y (?z u) = 0"
    from on[OF h] obtain r where r: "r \<in> {0..1}" "?z u = edge_point x y r" by blast
    show False by (rule mx_edge_inward[OF orb inw r uu]) (use before h in auto)
  qed
  have "line_side v1 v2 (?z u) \<noteq> 0"
    by (rule side[OF side1(2) mx_launch_segment[OF side1(1) _ sides(1,3)[OF u(1) order_refl]] sides(2)])
  moreover have "line_side v3 v0 (?z u) \<noteq> 0"
    by (rule side[OF side3(2) mx_launch_segment[OF side3(1) _ sides(3,1)[OF u(1) order_refl]] sides(4)])
  ultimately have "mx_on_rung (v0,v1) (?z u)"
    using boundary mid mx_launch_segment[OF exit _ sides(4,2)[OF u(1) order_refl]]
    by (auto simp: mx_on_rung_def)
  with u(1) prev b_gt show ?thesis by (intro exI[of _ u]) auto
qed

lemma mx_polygon_compact:
  assumes bounds: "\<And>x y. mx_margin v0 v1 v2 v3 (x,y) \<le> 0 \<Longrightarrow>
     l \<le> x \<and> x \<le> u \<and> b \<le> y \<and> y \<le> t"
  shows "compact {z. mx_margin v0 v1 v2 v3 z \<le> 0}"
proof -
  let ?R = "{z. mx_margin v0 v1 v2 v3 z \<le> 0}"
  have closed: "closed ?R" unfolding mx_margin_def line_side_def
    by (intro closed_Collect_le continuous_intros)
  have "?R = ({l..u} \<times> {b..t}) \<inter> ?R" using bounds by fastforce
  moreover have "compact (({l..u} \<times> {b..t}) \<inter> ?R)"
    by (intro compact_Int_closed compact_Times compact_Icc closed)
  ultimately show ?thesis by simp
qed

theorem mx_launch_orbit:
  assumes positive: "\<And>z. 0 < pev pA z" and floor: "\<And>a b. m \<le> L a b"
    and root: "root_ok 8 pB l u up" "l < bs" "bs < u" "pev pB bs = 0"
    and interior: "mx_margin v0 v1 v2 v3 (0,bs) < 0"
    and region: "compact {z. mx_margin v0 v1 v2 v3 z \<le> 0}"
    and unique: "\<And>x y. mx_margin v0 v1 v2 v3 (x,y) \<le> 0 \<Longrightarrow>
      Fa x y = 0 \<Longrightarrow> Fb x y = 0 \<Longrightarrow> (x,y) = (0,bs)"
    and checks: "mx_corner_ok v0 v1 v2 v3" "mx_edge_in pA pB v1 v2"
      "mx_corner_ok v1 v2 v3 v0" "snd v2 < bs" "snd v3 < bs"
      "mx_corner_ok v2 v3 v0 v1" "mx_edge_in pA pB v3 v0" "mx_corner_ok v3 v0 v1 v2"
    and above: "bs < snd v0" "bs < snd v1"
  shows "\<exists>p. mx_on_rung (v0,v1) p \<and> gradient.existence_ivl 0 p = UNIV \<and>
    (gradient.flow 0 p \<longlongrightarrow> (0,bs)) at_bot \<and>
    (\<forall>t\<le>0. bs < snd (gradient.flow 0 p t))"
proof -
  let ?q = "(0,bs)"
  let ?R = "{z. mx_margin v0 v1 v2 v3 z \<le> 0}"
  let ?L = "\<lambda>z. L (fst z) (snd z)"
  let ?K = "{z\<in>?R. bs \<le> snd z \<and> ?L z \<le> C}"
  let ?E = "edge_point v0 v1 ` {0..1}"
  have E: "compact ?E" by (intro compact_continuous_image compact_Icc)
    (auto simp: edge_point_def intro!: continuous_intros)
  have bs_E: "bs < snd z" if "z \<in> ?E" for z
  proof -
    from that obtain r where r: "0 \<le> r" "r \<le> 1" "snd z = snd v0 + r * (snd v1 - snd v0)"
      by (auto simp: edge_point_def)
    have "min (snd v0) (snd v1) \<le> snd z"
      unfolding r(3) by (simp add: algebra_simps; use mx_lerp_bounds(1)[OF r(1,2), of
        "min (snd v0) (snd v1)" "snd v0" "snd v1" "max (snd v0) (snd v1)"] in
        \<open>simp add: algebra_simps\<close>)
    with above show ?thesis by simp
  qed
  have not_E: "?q \<notin> ?E" using bs_E[of ?q] by auto
  have K: "compact ?K"
  proof -
    have b: "closed {z. bs \<le> snd z}" by (intro closed_Collect_le continuous_intros)
    have l: "closed (?L -` {..C} \<inter> ?R)"
      by (rule closed_vimage_Int[OF closed_atMost field_continuity(1) compact_imp_closed[OF region]])
    have "?K = (?R \<inter> {z. bs \<le> snd z}) \<inter> (?L -` {..C} \<inter> ?R)" by auto
    then show ?thesis using compact_Int_closed[OF compact_Int_closed[OF region b] l] by simp
  qed
  have stat: "gradient_flow_field ?q = 0"
    using root(4) by (simp add: gradient_flow_field_def Fa_def Fb_def zero_prod_def)
  let ?z = "\<lambda>n. bs + inverse (real (Suc n))"
  let ?seed = "\<lambda>n. (a_star (?z n),?z n)"
  have zz: "?z \<longlonglongrightarrow> bs" by (rule LIMSEQ_inverse_real_of_nat_add)
  have seeds: "?seed \<longlonglongrightarrow> ?q"
  proof -
    have [tendsto_intros]: "((\<lambda>n. pev p (?z n)) \<longlonglongrightarrow> pev p bs)" for p
      by (rule isCont_tendsto_compose[OF pev_cont zz])
    have nz: "pev pA bs \<noteq> 0" using positive[of bs] by simp
    have "?seed \<longlonglongrightarrow> (a_star bs,bs)" unfolding a_star_def by (intro tendsto_intros zz nz)
    then show ?thesis using root(4) by (simp add: a_star_def)
  qed
  have mc: "continuous_on UNIV (mx_margin v0 v1 v2 v3)"
    unfolding mx_margin_def line_side_def by (intro continuous_intros)
  have h: "((\<lambda>n. mx_margin v0 v1 v2 v3 (?seed n)) \<longlonglongrightarrow> mx_margin v0 v1 v2 v3 ?q)"
    by (rule continuous_on_tendsto_compose[OF mc seeds]) simp_all
  have ev: "eventually (\<lambda>n. mx_margin v0 v1 v2 v3 (?seed n) < 0 \<and> ?z n < u) sequentially"
    by (rule eventually_conj[OF order_tendstoD(2)[OF h interior] order_tendstoD(2)[OF zz root(3)]])
  then obtain N where N: "\<And>n. N \<le> n \<Longrightarrow> mx_margin v0 v1 v2 v3 (?seed n) < 0 \<and> ?z n < u"
    by (auto simp: eventually_sequentially)
  let ?p = "\<lambda>n. ?seed (n + N)"
  have plim: "?p \<longlonglongrightarrow> ?q" by (rule LIMSEQ_ignore_initial_segment[OF seeds])
  have start: "mx_margin v0 v1 v2 v3 (?p n) < 0" "bs < snd (?p n)" "?L (?p n) < C" for n
  proof -
    show "mx_margin v0 v1 v2 v3 (?p n) < 0" "bs < snd (?p n)" using N[of "n + N"] by simp_all
    from root_ok_sound[OF root(1)] root have uniq: "\<exists>!z. l < z \<and> z < u \<and> pev pB z = 0" by auto
    have sb: "bs < ?z (n + N)" by simp
    have "\<not> pev pB (?z (n + N)) = 0"
    proof
      assume z: "pev pB (?z (n + N)) = 0"
      have p: "l < ?z (n + N) \<and> ?z (n + N) < u \<and> pev pB (?z (n + N)) = 0"
        using less_trans[OF root(2) sb] N[of "n + N"] z by simp
      have q: "l < bs \<and> bs < u \<and> pev pB bs = 0" using root(2-4) by simp
      have "bs = ?z (n + N)" using uniq p q by (metis ex1E)
      with sb show False by simp
    qed
    then have "0 < pev pB (?z (n + N)) ^ 2 / pev pA (?z (n + N))" using positive[of "?z (n + N)"] by simp
    with backbone_loss[OF less_imp_neq[OF positive, symmetric], of "a_star (?z (n + N))" "?z (n + N)"]
    show "?L (?p n) < C" by simp
  qed
  have forward: "{0..} \<subseteq> gradient.existence_ivl 0 z" for z
    by (rule gradient_flow_forward_complete[OF floor])
  have exits: "\<exists>t\<ge>0. gradient.flow 0 (?p n) t \<in> ?E \<and>
      (\<forall>s\<in>{0..t}. gradient.flow 0 (?p n) s \<in> ?K)" for n
  proof -
    let ?f = "gradient.flow 0 (?p n)"
    let ?a = "\<lambda>t. fst (?f t)" let ?b = "\<lambda>t. snd (?f t)"
    have orb: "orbit_on {0..} ?a ?b" by (rule gradient_flow_orbit[OF forward])
    have en: "mx_margin v0 v1 v2 v3 (?a 0,?b 0) < 0" "bs < ?b 0" "L (?a 0) (?b 0) < C"
      using start[of n] by simp_all
    from mx_launch_first_exit[OF orb positive root(4) en region unique checks]
    obtain t where t: "0 \<le> t" "mx_on_rung (v0,v1) (?a t,?b t)"
      "\<forall>s\<in>{0..t}. mx_margin v0 v1 v2 v3 (?a s,?b s) \<le> 0 \<and> bs < ?b s" by blast
    have inE: "?f t \<in> ?E" using t(2) by (auto simp: mx_on_rung_def)
    have inK: "?f s \<in> ?K" if s: "s \<in> {0..t}" for s
    proof -
      have st: "0 \<le> s" using s by simp
      have l: "?L (?f s) \<le> ?L (?p n)" using loss_nonincreasing[OF orb order_refl st] by simp
      from bspec[OF t(3) s] l start(3)[of n] show ?thesis by simp
    qed
    show ?thesis by (intro exI[of _ t] conjI t(1) inE ballI inK)
  qed
  let ?T = "\<lambda>n. SOME t. 0 \<le> t \<and> gradient.flow 0 (?p n) t \<in> ?E \<and>
    (\<forall>s\<in>{0..t}. gradient.flow 0 (?p n) s \<in> ?K)"
  have t: "0 \<le> ?T n" "gradient.flow 0 (?p n) (?T n) \<in> ?E"
    "\<And>s. s \<in> {0..?T n} \<Longrightarrow> gradient.flow 0 (?p n) s \<in> ?K" for n
    using someI_ex[OF exits[of n]] by blast+
  obtain p where p: "p \<in> ?E" "gradient.existence_ivl 0 p = UNIV"
    and past: "\<And>t. t \<le> 0 \<Longrightarrow> gradient.flow 0 p t \<in> ?K"
    using gradient_compact_shooting[OF floor K E not_E plim stat t(1,2,3)] by blast
  let ?f = "gradient.flow 0 p"
  have orb: "orbit_on {..0} (\<lambda>t. fst (?f t)) (\<lambda>t. snd (?f t))"
    by (rule gradient_flow_orbit) (simp add: p)
  have unique_K: "z = ?q" if "z \<in> ?K" "Fa (fst z) (snd z) = 0" "Fb (fst z) (snd z) = 0" for z
  proof -
    have "mx_margin v0 v1 v2 v3 (fst z,snd z) \<le> 0" using that(1) by simp
    from unique[OF this that(2,3)] have "(fst z,snd z) = ?q" .
    then show ?thesis by simp
  qed
  have "((\<lambda>t. (fst (?f t),snd (?f t))) \<longlongrightarrow> ?q) at_bot"
  proof (rule compact_backward_limit[where K="?K"])
    show "orbit_on {..0} (\<lambda>t. fst (?f t)) (\<lambda>t. snd (?f t))" by (rule orb)
    show "compact ?K" by (rule K)
    show "(fst (?f t),snd (?f t)) \<in> ?K" if "t \<le> 0" for t using past[OF that] by simp
    show "z = ?q" if "z \<in> ?K" "Fa (fst z) (snd z) = 0" "Fb (fst z) (snd z) = 0" for z
      by (rule unique_K[OF that])
  qed
  then have limit: "(?f \<longlongrightarrow> ?q) at_bot" by simp
  have strict: "bs < snd (?f t)" if t: "t \<le> 0" for t
  proof (rule ccontr)
    assume "\<not> ?thesis"
    with past[OF t] have eq: "snd (?f t) = bs" and loss: "?L (?f t) \<le> C" by auto
    have "fst (?f t) = 0" using loss positive[of bs]
      by (auto simp: eq L_def root(4) mult_le_0_iff)
    with eq have q: "?f t = ?q" by (cases "?f t") simp
    have "gradient.flow 0 (?f t) (-t) = ?f (t + (-t))"
      by (rule gradient_flow_rebase) (simp_all add: p)
    then have "p = ?q" by (simp add: q gradient_flow_stationary[OF stat])
    with not_E p show False by simp
  qed
  have "mx_on_rung (v0,v1) p" using p(1) by (auto simp: mx_on_rung_def)
  with p(2) limit strict show ?thesis by (intro exI[of _ p]) blast
qed

end

end
