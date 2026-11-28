theory Wall_Identity
  imports Wall_Uniform Wall_Bracket
begin

section \<open>Reparametrizing a monotone shot\<close>

lemma wall_increasing_coordinate:
  fixes Y Y' :: "real \<Rightarrow> real"
  assumes der: "\<And>t. t \<le> T \<Longrightarrow> (Y has_real_derivative Y' t) (at t)"
    and speed: "\<And>t. t \<le> T \<Longrightarrow> 0 < Y' t"
  shows "strict_mono_on {..T} Y"
proof (rule strict_mono_onI)
  fix t s
  assume r: "t \<in> {..T}" "s \<in> {..T}" "t < s"
  show "Y t < Y s"
  proof (rule DERIV_pos_imp_increasing[OF r(3)])
    fix u assume u: "t \<le> u" "u \<le> s"
    have "u \<le> T" using u r by auto
    then show "\<exists>d. (Y has_real_derivative d) (at u) \<and> 0 < d" using der speed by blast
  qed
qed

lemma wall_projection_image:
  fixes Y :: "real \<Rightarrow> real"
  assumes mono: "strict_mono_on {..T} Y"
    and c: "\<And>t. t \<le> T \<Longrightarrow> isCont Y t"
    and start: "\<And>t. t \<le> T \<Longrightarrow> y0 < Y t"
    and limit: "(Y \<longlongrightarrow> y0) at_bot"
  shows "Y ` {..T} = {y0<..Y T}"
proof (intro equalityI subsetI)
  fix y assume "y \<in> Y ` {..T}"
  then obtain t where t: "t \<le> T" "y = Y t" by auto
  have "Y t \<le> Y T" using strict_mono_on_imp_mono_on[OF mono] t
    unfolding mono_on_def by auto
  then show "y \<in> {y0<..Y T}" using start[OF t(1)] t by auto
next
  fix y assume y: "y \<in> {y0<..Y T}"
  have y': "y0 < y" "y \<le> Y T" using y by auto
  from order_tendstoD(2)[OF limit y'(1)] eventually_le_at_bot[of T]
  have "eventually (\<lambda>t. Y t < y \<and> t \<le> T) at_bot" by eventually_elim simp
  then obtain t where t: "Y t < y" "t \<le> T"
    using eventually_happens by fastforce
  have cont: "\<forall>s. t \<le> s \<and> s \<le> T \<longrightarrow> isCont Y s" using c by blast
  from IVT[OF less_imp_le[OF t(1)] y'(2) t(2) cont] show "y \<in> Y ` {..T}" by auto
qed

lemma wall_projection_inverse:
  fixes Y Y' :: "real \<Rightarrow> real"
  assumes der: "\<And>t. t \<le> T \<Longrightarrow> (Y has_real_derivative Y' t) (at t)"
    and speed: "\<And>t. t \<le> T \<Longrightarrow> 0 < Y' t"
    and start: "\<And>t. t \<le> T \<Longrightarrow> y0 < Y t"
    and limit: "(Y \<longlongrightarrow> y0) at_bot"
  defines "I \<equiv> inv_into {..T} Y"
  shows "\<And>b. b \<in> {y0<..Y T} \<Longrightarrow> I b \<le> T \<and> Y (I b) = b"
    and "continuous_on {y0<..Y T} I"
    and "\<And>b. b \<in> {y0<..<Y T} \<Longrightarrow>
      (I has_real_derivative inverse (Y' (I b))) (at b)"
proof -
  have c: "isCont Y t" if "t \<le> T" for t by (rule DERIV_isCont[OF der[OF that]])
  have mono: "strict_mono_on {..T} Y" by (rule wall_increasing_coordinate[OF der speed])
  have inj: "inj_on Y {..T}" by (rule strict_mono_on_imp_inj_on[OF mono])
  have img: "Y ` {..T} = {y0<..Y T}" by (rule wall_projection_image[OF mono c start limit])
  show I: "I b \<le> T \<and> Y (I b) = b" if "b \<in> {y0<..Y T}" for b
    using that img unfolding I_def by (metis inv_into_into f_inv_into_f atMost_iff)
  show cont: "continuous_on {y0<..Y T} I"
  proof (rule continuous_onI)
    fix b eps :: real
    assume eps: "0 < eps" and b: "b \<in> {y0<..Y T}"
    from I[OF b] have bt: "I b \<le> T" "Y (I b) = b" by auto
    let ?l = "I b - 1"
    let ?D = "{?l..T}"
    have sub: "?D \<subseteq> {..T}" by auto
    have lT: "?l \<in> {..T}" and bT: "I b \<in> {..T}" using bt by auto
    have llt: "?l < I b" by simp
    have low: "Y ?l < b" using strict_mono_onD[OF mono lT bT llt] bt(2) by simp
    have D: "continuous_on ?D Y"
      by (rule continuous_at_imp_continuous_on) (use c in auto)
    have J: "continuous_on (Y ` ?D) I"
      by (rule continuous_on_inv[OF D compact_Icc])
         (use sub inv_into_f_f[OF inj] in \<open>auto simp: I_def\<close>)
    have bounds: "u \<in> Y ` ?D" if "Y ?l \<le> u" "u \<le> Y T" for u
    proof -
      have ct: "\<forall>s. ?l \<le> s \<and> s \<le> T \<longrightarrow> isCont Y s" using c by auto
      from IVT[OF that _ ct] bt show ?thesis by force
    qed
    have B: "b \<in> Y ` ?D" using low b by (auto intro: bounds)
    from continuous_onE[OF J B eps] obtain d where d: "0 < d"
      and close: "\<And>u. u \<in> Y ` ?D \<Longrightarrow> dist u b \<le> d \<Longrightarrow>
         dist (I u) (I b) < eps" by blast
    let ?d = "min d (b - Y ?l)"
    have pos: "0 < ?d" using d low by simp
    show "\<exists>d>0. \<forall>u\<in>{y0<..Y T}. dist u b < d \<longrightarrow> dist (I u) (I b) \<le> eps"
    proof (intro exI[of _ ?d] conjI pos ballI impI)
      fix u assume u: "u \<in> {y0<..Y T}" "dist u b < ?d"
      have uD: "u \<in> Y ` ?D"
        by (rule bounds) (use u in \<open>auto simp: dist_real_def abs_less_iff\<close>)
      have "dist u b \<le> d" using u(2) by simp
      from close[OF uD this] show "dist (I u) (I b) \<le> eps" by simp
    qed
  qed
  fix b assume b: "b \<in> {y0<..<Y T}"
  have b': "b \<in> {y0<..Y T}" using b by auto
  have x: "y0 < b" "b < Y T" using b by auto
  have sub: "{y0<..<Y T} \<subseteq> {y0<..Y T}" by auto
  have cb: "isCont I b" using continuous_on_subset[OF cont sub] b
    by (auto simp: continuous_on_eq_continuous_at open_greaterThanLessThan)
  from I[OF b'] have bt: "I b \<le> T" by blast
  have id: "Y (I u) = u" if "y0 < u" "u < Y T" for u using I that by auto
  show "(I has_real_derivative inverse (Y' (I b))) (at b)"
    by (rule DERIV_inverse_function[OF der[OF bt] less_imp_neq[OF speed[OF bt], symmetric] x id cb])
qed


lemma wall_monotone_graph:
  fixes X Y F G :: "real \<Rightarrow> real"
  assumes X: "\<And>t. t \<le> T \<Longrightarrow> (X has_real_derivative F t) (at t)"
    and Y: "\<And>t. t \<le> T \<Longrightarrow> (Y has_real_derivative G t) (at t)"
    and speed: "\<And>t. t \<le> T \<Longrightarrow> 0 < G t"
    and above: "\<And>t. t \<le> T \<Longrightarrow> y < Y t"
    and limits: "(X \<longlongrightarrow> x) at_bot" "(Y \<longlongrightarrow> y) at_bot"
  obtains U I where "U y = x" "continuous_on {y..Y T} U"
    "\<And>b. b \<in> {y<..Y T} \<Longrightarrow> I b \<le> T \<and> Y (I b) = b \<and> X (I b) = U b"
    "\<And>b. b \<in> {y<..<Y T} \<Longrightarrow> (U has_real_derivative F (I b) / G (I b)) (at b)"
proof -
  let ?I = "inv_into {..T} Y"
  let ?U = "\<lambda>b. if b = y then x else X (?I b)"
  note inv = wall_projection_inverse[where T=T and Y=Y and Y'=G, OF Y speed above limits(2)]
  have iv: "?I b \<le> T \<and> Y (?I b) = b" if "b \<in> {y<..Y T}" for b
    by (rule inv(1)) (use that in auto)
  have ic: "continuous_on {y<..Y T} ?I" by (rule inv(2)) auto
  have id: "(?I has_real_derivative inverse (G (?I b))) (at b)" if "b \<in> {y<..<Y T}" for b
    by (rule inv(3)) (use that in auto)
  have mono: "strict_mono_on {..T} Y" by (rule wall_increasing_coordinate[OF Y speed])
  have continuous_X: "continuous_on {..T} X"
    by (rule continuous_at_imp_continuous_on) (use X DERIV_isCont in auto)
  have continuous_open: "continuous_on {y<..Y T} (X \<circ> ?I)"
    unfolding comp_def by (rule continuous_on_compose2[OF continuous_X ic])
       (use iv in auto)
  have graph: "?I b \<le> T \<and> Y (?I b) = b \<and> X (?I b) = ?U b"
    if "b \<in> {y<..Y T}" for b using iv[OF that] that by auto
  have cont: "continuous_on {y..Y T} ?U"
  proof (rule continuous_onI)
    fix b eps :: real
    assume eps: "0 < eps" and b: "b \<in> {y..Y T}"
    show "\<exists>d>0. \<forall>u\<in>{y..Y T}. dist u b < d \<longrightarrow> dist (?U u) (?U b) \<le> eps"
    proof (cases "b = y")
      case True
      from tendstoD[OF limits(1) eps] obtain a where a: "\<And>t. t \<le> a \<Longrightarrow> dist (X t) x < eps"
        unfolding eventually_at_bot_linorder by blast
      let ?a = "min a T"
      let ?d = "Y ?a - y"
      have d: "0 < ?d" using above[of ?a] by simp
      show ?thesis
      proof (intro exI[of _ ?d] conjI d ballI impI)
        fix u assume u: "u \<in> {y..Y T}" "dist u b < ?d"
        show "dist (?U u) (?U b) \<le> eps"
        proof (cases "u = y")
          case True with \<open>b = y\<close> eps show ?thesis by simp
        next
          case False
          have u': "u \<in> {y<..Y T}" using u False by auto
          have "?I u \<le> ?a"
          proof (rule ccontr)
            assume "\<not> ?I u \<le> ?a"
            then have lt: "?a < ?I u" by (rule linorder_not_le[THEN iffD1])
            from strict_mono_onD[OF mono _ _ lt] graph[OF u'] have "Y ?a < u" by auto
            then show False using u(2) \<open>b = y\<close> by (simp add: dist_real_def abs_less_iff)
          qed
          then show ?thesis using a[of "?I u"] False \<open>b = y\<close> by simp
        qed
      qed
    next
      case False
      have b': "b \<in> {y<..Y T}" using b False by auto
      from continuous_onE[OF continuous_open b' eps] obtain d where d: "0 < d"
        and near: "\<And>u. u \<in> {y<..Y T} \<Longrightarrow> dist u b \<le> d \<Longrightarrow>
           dist ((X \<circ> ?I) u) ((X \<circ> ?I) b) < eps" by blast
      let ?d = "min d (b-y)"
      have pos: "0 < ?d" using d b' by simp
      show ?thesis
      proof (intro exI[of _ ?d] conjI pos ballI impI)
        fix u assume u: "u \<in> {y..Y T}" "dist u b < ?d"
        then have "u \<in> {y<..Y T}" using b' by (auto simp: dist_real_def abs_less_iff)
        with u b' near[of u] show "dist (?U u) (?U b) \<le> eps" by auto
      qed
    qed
  qed
  have der: "(?U has_real_derivative F (?I b) / G (?I b)) (at b)"
    if b: "b \<in> {y<..<Y T}" for b
  proof -
    have b': "b \<in> {y<..Y T}" using b by auto
    have d: "((\<lambda>u. X (?I u)) has_real_derivative F (?I b) * inverse (G (?I b))) (at b)"
      by (rule DERIV_chain2[OF X[OF conjunct1[OF graph[OF b']]] id[OF b]])
    have e: "0 < b - y" using b by simp
    have ev: "eventually (\<lambda>u. X (?I u) = ?U u) (nhds b)"
      unfolding eventually_nhds_metric
      by (intro exI[of _ "b-y"] conjI e) (auto simp: dist_real_def abs_less_iff)
    have dv: "F (?I b) * inverse (G (?I b)) = F (?I b)/G (?I b)"
      by (simp only: divide_inverse)
    from DERIV_cong_ev[OF refl ev dv, THEN iffD1, OF d] show ?thesis .
  qed
  show thesis
  proof (rule that[of ?U ?I])
    show "?U y = x" by simp
    show "continuous_on {y..Y T} ?U" by (rule cont)
    fix b
    show "b \<in> {y<..Y T} \<Longrightarrow> ?I b \<le> T \<and> Y (?I b) = b \<and> X (?I b) = ?U b" by (rule graph)
    show "b \<in> {y<..<Y T} \<Longrightarrow> (?U has_real_derivative F (?I b) / G (?I b)) (at b)" by (rule der)
  qed
qed

context model
begin

lemma wall_section_from_common_point:
  assumes z: "{..T} \<subseteq> gradient.existence_ivl 0 z"
    and w: "{..S} \<subseteq> gradient.existence_ivl 0 w"
    and zspeed: "\<And>u. u \<le> T \<Longrightarrow> 0 < Fb (fst (gradient.flow 0 z u)) (snd (gradient.flow 0 z u))"
    and wspeed: "\<And>u. u \<le> S \<Longrightarrow> 0 < Fb (fst (gradient.flow 0 w u)) (snd (gradient.flow 0 w u))"
    and past: "t \<le> T" "s \<le> S" "gradient.flow 0 z t = gradient.flow 0 w s"
    and finish: "snd (gradient.flow 0 z T) = snd (gradient.flow 0 w S)"
  shows "gradient.flow 0 z T = gradient.flow 0 w S"
proof -
  let ?Z = "gradient.flow 0 z"
  let ?W = "gradient.flow 0 w"
  have zmono: "strict_mono_on {..T} (snd \<circ> ?Z)"
    by (rule wall_increasing_coordinate[where Y'="\<lambda>u. Fb (fst (?Z u)) (snd (?Z u))"])
       (use gradient_flow_orbit z zspeed in \<open>auto simp: orbit_on_def Fb_def comp_def\<close>)
  have wmono: "strict_mono_on {..S} (snd \<circ> ?W)"
    by (rule wall_increasing_coordinate[where Y'="\<lambda>u. Fb (fst (?W u)) (snd (?W u))"])
       (use gradient_flow_orbit w wspeed in \<open>auto simp: orbit_on_def Fb_def comp_def\<close>)
  have at_z: "?Z (t+u) = gradient.flow 0 (?Z t) u" if "t+u \<le> T" for u
    by (rule gradient_flow_rebase[symmetric]) (use z past that in auto)
  have at_w: "?W (s+u) = gradient.flow 0 (?W s) u" if "s+u \<le> S" for u
    by (rule gradient_flow_rebase[symmetric]) (use w past that in auto)
  have eq: "?Z (t+u) = ?W (s+u)" if "t+u \<le> T" "s+u \<le> S" for u
    using at_z[OF that(1)] at_w[OF that(2)] past(3) by simp
  show ?thesis
  proof (rule linorder_cases[of "T-t" "S-s"])
    assume lt: "T-t < S-s"
    have times: "t+(T-t) \<le> T" "s+(T-t) \<le> S" using lt by simp_all
    have "(snd \<circ> ?W) (s+(T-t)) < (snd \<circ> ?W) S"
      by (rule strict_mono_onD[OF wmono]) (use lt in auto)
    with eq[OF times] finish show ?thesis by simp
  next
    assume same: "T-t = S-s"
    have times: "t+(T-t) \<le> T" "s+(T-t) \<le> S" using same by simp_all
    have "s+(T-t) = S" using same by linarith
    with eq[OF times] show ?thesis by simp
  next
    assume lt: "S-s < T-t"
    have times: "t+(S-s) \<le> T" "s+(S-s) \<le> S" using lt by simp_all
    have "(snd \<circ> ?Z) (t+(S-s)) < (snd \<circ> ?Z) T"
      by (rule strict_mono_onD[OF zmono]) (use lt in auto)
    with eq[OF times] finish show ?thesis by simp
  qed
qed

end


section \<open>A checked contracting launch cone\<close>

definition wall_contracting_launch_ok where
  "wall_contracting_launch_ok A B W =
    (let X = box_iv (wl_x W); Y = box_iv (wl_y W); R = box_iv (0,wl_reach W);
         V = box_iv (wl_slopes W); Z = Y+R;
         F = wall_launch_a A B X Y R V; G = wall_launch_b A B X Y R V;
         Fx = iv (-2) * wall_ivp A Z;
         Gx = iv 2 * (wall_ivp (pder B) Z - (X+R * V) * wall_ivp (pder A) Z)
     in 0 < lower G \<and> upper (Fx * G-F * Gx) \<le> 0)"

definition wall_unique_critical_ok where
  "wall_unique_critical_ok A B Y =
    (let a = fst Y; b = snd Y; AA = wall_ivp A (box_iv Y); P = bn_p A B
     in a < b \<and> (0 < lower AA \<or> upper AA < 0) \<and>
        (root_ok 0 P a b True \<or> root_ok 0 P a b False))"

context model
begin

lemma wall_unique_critical_sound:
  assumes ok: "wall_unique_critical_ok pA pB Y"
    and a: "fst Y < y" "y < snd Y" "gradient_flow_field (x,y) = 0"
    and b: "fst Y < y'" "y' < snd Y" "gradient_flow_field (x',y') = 0"
  shows "x = x'" "y = y'"
proof -
  let ?I = "box_iv Y"
  from ok have l: "fst Y < snd Y" and nz: "0 < lower (wall_ivp pA ?I) \<or> upper (wall_ivp pA ?I) < 0"
    and root: "\<exists>up. root_ok 0 (bn_p pA pB) (fst Y) (snd Y) up"
    by (auto simp: wall_unique_critical_ok_def Let_def)
  have A: "pev pA t \<noteq> 0" if "fst Y < t" "t < snd Y" for t
  proof -
    have I: "t \<in> set_of ?I" by (rule box_iv_sound) (use that in auto)
    from iv_poly_sound[OF I, of pA] nz show ?thesis by (auto simp: set_of_eq)
  qed
  from a(3) b(3) have stat: "Fa x y = 0" "Fb x y = 0" "Fa x' y' = 0" "Fb x' y' = 0"
    by (simp_all add: gradient_flow_field_def zero_prod_def)
  from critical_iff[OF A[OF a(1,2)], of x] critical_iff[OF A[OF b(1,2)], of x'] stat
  have roots: "x = a_star y" "x' = a_star y'" "pev (bn_p pA pB) y = 0" "pev (bn_p pA pB) y' = 0"
    by simp_all
  from root obtain up where "root_ok 0 (bn_p pA pB) (fst Y) (snd Y) up" by blast
  from root_ok_sound[OF this l] roots a b show "y = y'" by blast
  with roots show "x = x'" by simp
qed

lemma wall_ratio_derivative:
  assumes nz: "Fb u b \<noteq> 0"
  shows "((\<lambda>x. Fa x b / Fb x b) has_real_derivative
    ((-2 * pev pA b) * Fb u b - Fa u b * (2 * pev (pder pB) b - 2 * u * pev (pder pA) b))
    / (Fb u b)^2) (at u)"
proof -
  have F: "((\<lambda>x. Fa x b) has_real_derivative -2 * pev pA b) (at u)"
    unfolding Fa_def by (auto intro!: derivative_eq_intros simp: algebra_simps)
  have G: "((\<lambda>x. Fb x b) has_real_derivative 2 * pev (pder pB) b - 2 * u * pev (pder pA) b) (at u)"
    unfolding Fb_def by (auto intro!: derivative_eq_intros simp: algebra_simps power2_eq_square)
  from DERIV_divide[OF F G nz] show ?thesis by (simp add: mult.commute power2_eq_square)
qed

lemma wall_contracting_launch_sound:
  assumes ok: "wall_contracting_launch_ok pA pB W"
    and X: "x \<in> set_of (box_iv (wl_x W))" and Y: "y \<in> set_of (box_iv (wl_y W))"
    and stat: "gradient_flow_field (x,y) = 0"
    and t: "0 < t" "t \<le> wl_reach W"
    and v: "fst (wl_slopes W) \<le> v" "v \<le> snd (wl_slopes W)"
  shows "\<exists>D. ((\<lambda>u. Fa u (y+t) / Fb u (y+t)) has_real_derivative D) (at (x+t * v)) \<and> D \<le> 0"
proof -
  let ?X = "box_iv (wl_x W)"
  let ?Y = "box_iv (wl_y W)"
  let ?R = "box_iv (0,wl_reach W)"
  let ?V = "box_iv (wl_slopes W)"
  let ?Z = "?Y+?R"
  let ?F = "wall_launch_a pA pB ?X ?Y ?R ?V"
  let ?G = "wall_launch_b pA pB ?X ?Y ?R ?V"
  let ?Fx = "iv (-2) * wall_ivp pA ?Z"
  let ?Gx = "iv 2 * (wall_ivp (pder pB) ?Z - (?X+?R * ?V) * wall_ivp (pder pA) ?Z)"
  from ok have tests: "0 < lower ?G" "upper (?Fx * ?G-?F * ?Gx) \<le> 0"
    by (simp_all add: wall_contracting_launch_ok_def Let_def)
  have R: "t \<in> set_of ?R" by (rule box_iv_sound) (use t in auto)
  have V: "v \<in> set_of ?V" by (rule box_iv_sound[OF v])
  have Z: "y+t \<in> set_of ?Z" by (rule plus_in_intervalI[OF Y R])
  let ?u = "x+t * v"
  have station: "Fa x y = 0" "Fb x y = 0" using stat by (simp_all add: gradient_flow_field_def zero_prod_def)
  note rates = wall_launch_field[OF X Y R V t(1) station]
  have Fx: "-2 * pev pA (y+t) \<in> set_of ?Fx"
    by (intro times_in_intervalI in_interval_to_interval iv_poly_sound[OF Z])
  have Gx: "2 * (pev (pder pB) (y+t) - ?u * pev (pder pA) (y+t)) \<in> set_of ?Gx"
    by (intro times_in_intervalI in_interval_to_interval minus_in_intervalI plus_in_intervalI
          X R V iv_poly_sound[OF Z])
  let ?g = "Fb ?u (y+t)"
  let ?f = "Fa ?u (y+t)"
  let ?N = "(-2 * pev pA (y+t)) * ?g - ?f * (2 * pev (pder pB) (y+t) - 2 * ?u * pev (pder pA) (y+t))"
  have "lower ?G \<le> ?g/t" using rates(2) by (simp only: set_of_eq atLeastAtMost_iff; blast)
  from less_le_trans[OF tests(1) this] t(1) have g: "0 < ?g" by (simp add: zero_less_divide_iff)
  have eq: "?N/t = (-2 * pev pA (y+t)) * (?g/t) - (?f/t) * (2 * (pev (pder pB) (y+t) - ?u * pev (pder pA) (y+t)))"
    using t(1) by (simp add: field_simps algebra_simps)
  have div: "?N/t \<in> set_of (?Fx * ?G-?F * ?Gx)"
    unfolding eq by (rule minus_in_intervalI[OF times_in_intervalI[OF Fx rates(2)]
          times_in_intervalI[OF rates(1) Gx]])
  from div tests(2) have "?N/t \<le> 0" by (simp add: set_of_eq; linarith)
  then have "?N \<le> 0" using t(1) by (simp add: divide_le_eq)
  then have "?N / ?g^2 \<le> 0" by (rule divide_nonpos_nonneg[OF _ zero_le_power2])
  moreover have "((\<lambda>u. Fa u (y+t) / Fb u (y+t)) has_real_derivative ?N / ?g^2) (at ?u)"
    by (rule wall_ratio_derivative[OF less_imp_neq[OF g, symmetric]])
  ultimately show ?thesis by blast
qed

end

context model
begin

lemma wall_launch_graph:
  assumes past: "wall_past_cone y x e lo hi z"
    and exists: "{..0} \<subseteq> gradient.existence_ivl 0 z"
    and limit: "(gradient.flow 0 z \<longlongrightarrow> (x,y)) at_bot"
    and start: "snd z = e"
  obtains U I where "U y = x" "continuous_on {y..e} U"
    "\<And>b. b \<in> {y<..e} \<Longrightarrow> I b \<le> 0 \<and> gradient.flow 0 z (I b) = (U b,b)
       \<and> x+(b-y) * lo \<le> U b \<and> U b \<le> x+(b-y) * hi"
    "\<And>b. b \<in> {y<..<e} \<Longrightarrow> (U has_real_derivative Fa (U b) b / Fb (U b) b) (at b)"
proof -
  let ?f = "gradient.flow 0 z"
  let ?X = "\<lambda>t. fst (?f t)"
  let ?Y = "\<lambda>t. snd (?f t)"
  have X: "(?X has_real_derivative Fa (?X t) (?Y t)) (at t)" and
    Y: "(?Y has_real_derivative Fb (?X t) (?Y t)) (at t)" if "t \<le> 0" for t
    using gradient_flow_orbit[of "{t}" 0 z] exists that by (auto simp: orbit_on_def Fa_def Fb_def)
  have speed: "0 < Fb (?X t) (?Y t)" and above: "y < ?Y t" if "t \<le> 0" for t
    using past that unfolding wall_past_cone_def Let_def by blast+
  have ends: "(?X \<longlongrightarrow> x) at_bot" "(?Y \<longlongrightarrow> y) at_bot"
    using tendsto_fst[OF limit] tendsto_snd[OF limit] by simp_all
  obtain U I where U: "U y = x" "continuous_on {y..e} U"
    and graph: "\<And>b. b \<in> {y<..e} \<Longrightarrow> I b \<le> 0 \<and> ?Y (I b) = b \<and> ?X (I b) = U b"
    and D: "\<And>b. b \<in> {y<..<e} \<Longrightarrow>
      (U has_real_derivative Fa (?X (I b)) (?Y (I b)) / Fb (?X (I b)) (?Y (I b))) (at b)"
    using wall_monotone_graph[where T=0, OF X Y speed above ends] start by auto
  show thesis
  proof (rule that[OF U])
    fix b assume b: "b \<in> {y<..e}"
    from graph[OF b] past show "I b \<le> 0 \<and> ?f (I b) = (U b,b)
         \<and> x+(b-y) * lo \<le> U b \<and> U b \<le> x+(b-y) * hi"
      unfolding wall_past_cone_def Let_def by (metis (no_types, lifting) prod.collapse)
  next
    fix b assume b: "b \<in> {y<..<e}"
    then have b': "b \<in> {y<..e}" by auto
    from D[OF b] graph[OF b'] show "(U has_real_derivative Fa (U b) b / Fb (U b) b) (at b)" by simp
  qed
qed

lemma wall_shots_same_branch:
  assumes one: "wall_shot_at W R P" and two: "wall_shot_at V S Q"
    and root: "wall_unique_critical_ok pA pB (wl_y W)"
    and box: "wl_y W = wl_y V"
    and cone: "fst (wl_slopes W) \<le> fst (wl_slopes V)"
      "snd (wl_slopes V) \<le> snd (wl_slopes W)"
    and reach: "fst (wl_rung W) - fst (wl_y W) \<le> wl_reach W"
    and contraction: "wall_contracting_launch_ok pA pB W"
    and same_section: "fst R = fst S"
  shows "P = Q"
proof -
  from one obtain x y z T where z:
    "fst (wl_y W) < y" "y < snd (wl_y W)" "gradient_flow_field (x,y) = 0"
    "fst (wl_x W) \<le> x" "x \<le> snd (wl_x W)" "0 \<le> T"
    "{..T} \<subseteq> gradient.existence_ivl 0 z" "(gradient.flow 0 z \<longlongrightarrow> (x,y)) at_bot"
    "P = gradient.flow 0 z T" "wall_rung R P" "snd z = fst (wl_rung W)"
    "wall_past_cone y x (fst (wl_rung W)) (fst (wl_slopes W)) (snd (wl_slopes W)) z"
    "\<forall>t\<in>{0..T}. 0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))"
    unfolding wall_shot_at_def by blast
  from two[unfolded wall_shot_at_def box[symmetric]] obtain x' y' w S' where w:
    "fst (wl_y W) < y'" "y' < snd (wl_y W)" "gradient_flow_field (x',y') = 0"
    "0 \<le> S'" "{..S'} \<subseteq> gradient.existence_ivl 0 w" "(gradient.flow 0 w \<longlongrightarrow> (x',y')) at_bot"
    "Q = gradient.flow 0 w S'" "wall_rung S Q" "snd w = fst (wl_rung V)"
    "wall_past_cone y' x' (fst (wl_rung V)) (fst (wl_slopes V)) (snd (wl_slopes V)) w"
    "\<forall>t\<in>{0..S'}. 0 < Fb (fst (gradient.flow 0 w t)) (snd (gradient.flow 0 w t))"
    by blast
  have same: "x = x'" "y = y'" by (rule wall_unique_critical_sound[OF root z(1-3) w(1-3)])+
  let ?a = "fst (wl_rung W)"
  let ?b = "fst (wl_rung V)"
  let ?L = "fst (wl_slopes W)"
  let ?H = "snd (wl_slopes W)"
  let ?e = "min ?a ?b"
  let ?T = "?e-y"
  have z0: "{..0} \<subseteq> gradient.existence_ivl 0 z" and w0: "{..0} \<subseteq> gradient.existence_ivl 0 w"
    using z(6,7) w(4,5) by auto
  obtain f I where f: "f y = x" "continuous_on {y..?a} f"
    and fi: "\<And>b. b \<in> {y<..?a} \<Longrightarrow> I b \<le> 0 \<and> gradient.flow 0 z (I b) = (f b,b)
         \<and> x+(b-y) * ?L \<le> f b \<and> f b \<le> x+(b-y) * ?H"
    and df: "\<And>b. b \<in> {y<..<?a} \<Longrightarrow> (f has_real_derivative Fa (f b) b / Fb (f b) b) (at b)"
    using wall_launch_graph[OF z(12) z0 z(8) z(11)] by blast
  obtain g J where g: "g y = x" "continuous_on {y..?b} g"
    and gi: "\<And>b. b \<in> {y<..?b} \<Longrightarrow> J b \<le> 0 \<and> gradient.flow 0 w (J b) = (g b,b)
         \<and> x+(b-y) * fst (wl_slopes V) \<le> g b \<and> g b \<le> x+(b-y) * snd (wl_slopes V)"
    and dg: "\<And>b. b \<in> {y<..<?b} \<Longrightarrow> (g has_real_derivative Fa (g b) b / Fb (g b) b) (at b)"
    using wall_launch_graph[OF w(10) w0 w(6) w(9)] same by blast
  have a: "y < ?a" and b: "y < ?b" using z(12) w(10) same
    by (auto simp: wall_past_cone_def Let_def dest!: spec[of _ 0])
  have T: "0 < ?T" using a b by simp
  have contract: "\<exists>D. ((\<lambda>v. Fa v (y+t) / Fb v (y+t)) has_real_derivative D) (at u) \<and> D \<le> 0"
    if t: "t \<in> {0<..?T}" and low: "x+t * ?L \<le> u" and high: "u \<le> x+t * ?H" for t u
  proof -
    have t': "0 < t" "t \<le> wl_reach W" using t z(1) reach by (auto simp: min_def split: if_split_asm)
    have X: "x \<in> set_of (box_iv (wl_x W))" by (rule box_iv_sound[OF z(4,5)])
    have Y: "y \<in> set_of (box_iv (wl_y W))" by (rule box_iv_sound) (use z(1,2) in auto)
    let ?v = "(u-x)/t"
    have v: "?L \<le> ?v" "?v \<le> ?H" using low high t'(1)
      by (simp_all add: divide_le_eq le_divide_eq algebra_simps)
    from wall_contracting_launch_sound[OF contraction X Y z(3) t' v] t'(1)
    show ?thesis by simp
  qed
  let ?u = "\<lambda>t. f (y+t)"
  let ?v = "\<lambda>t. g (y+t)"
  let ?diff = "\<lambda>t. ?u t - ?v t"
  let ?rhs = "\<lambda>t x. Fa x (y+t) / Fb x (y+t)"
  let ?D = "\<lambda>t. ?rhs t (?u t) - ?rhs t (?v t)"
  have shifted: "continuous_on {0..?T} (\<lambda>t. y+t)" by (intro continuous_intros)
  have cf: "continuous_on {0..?T} ?u"
    by (rule continuous_on_compose2[OF f(2) shifted]) auto
  have cg: "continuous_on {0..?T} ?v"
    by (rule continuous_on_compose2[OF g(2) shifted]) auto
  have cont: "continuous_on {0..?T} ?diff" by (intro continuous_intros cf cg)
  have init: "?diff 0 = 0" using f(1) g(1) by simp
  have derivative: "(?diff has_real_derivative ?D t) (at t)" if "t \<in> {0<..<?T}" for t
  proof -
    have t: "y+t \<in> {y<..<?a}" "y+t \<in> {y<..<?b}" using that by auto
    have shift: "((\<lambda>s. y+s) has_real_derivative 1) (at t)"
      by (auto intro!: derivative_eq_intros)
    have du: "((\<lambda>s. y+s) has_real_derivative 1) (at t within UNIV)" using shift by simp
    have fu: "(?u has_real_derivative ?rhs t (?u t)) (at t)"
      using DERIV_chain2[OF df[OF t(1)] du] by simp
    have gv: "(?v has_real_derivative ?rhs t (?v t)) (at t)"
      using DERIV_chain2[OF dg[OF t(2)] du] by simp
    show ?thesis by (rule DERIV_diff[OF fu gv])
  qed
  have growth: "2 * ?diff t * ?D t \<le> 0 * (?diff t)^2 + 0^2"
    if t: "t \<in> {0<..<?T}" for t
  proof -
    have t': "t \<in> {0<..?T}" "0 \<le> t" "y+t \<in> {y<..?a}" "y+t \<in> {y<..?b}" using t by auto
    have f_bounds: "x+t * ?L \<le> ?u t" "?u t \<le> x+t * ?H" using fi[OF t'(3)] by auto
    have g_bounds: "x+t * ?L \<le> ?v t" "?v t \<le> x+t * ?H"
      using gi[OF t'(4)] mult_left_mono[OF cone(1) t'(2)] mult_left_mono[OF cone(2) t'(2)]
      by auto
    have "?diff t * ?D t \<le> 0 * (?diff t)^2"
    proof (rule wall_state_secant)
      fix u assume u: "u \<in> {min (?u t) (?v t)..max (?u t) (?v t)}"
      have bounds: "x+t * ?L \<le> min (?u t) (?v t)" "max (?u t) (?v t) \<le> x+t * ?H"
        using f_bounds g_bounds by simp_all
      have "min (?u t) (?v t) \<le> u" "u \<le> max (?u t) (?v t)" using u by simp_all
      from order_trans[OF bounds(1) this(1)] order_trans[OF this(2) bounds(2)]
      have "x+t * ?L \<le> u" "u \<le> x+t * ?H" .
      from contract[OF t'(1) this] show "\<exists>D. ((?rhs t) has_real_derivative D) (at u) \<and> D \<le> 0" .
    qed
    then have nonpos: "?diff t * ?D t \<le> 0" by simp
    have scaled: "2 * (?diff t * ?D t) \<le> 2 * 0" by (rule mult_left_mono[OF nonpos]) simp
    have bound: "2 * ?diff t * ?D t \<le> 0" using scaled by (simp only: mult.assoc mult_zero_right)
    have zero: "(0::real) * (?diff t)^2 + 0^2 = 0" by simp
    show ?thesis unfolding zero by (rule bound)
  qed
  have "\<bar>?diff ?T\<bar> \<le> sqrt (?T * exp (0 * ?T)) * \<bar>0\<bar>"
    by (rule wall_squared_growth[OF T order_refl cont init derivative growth])
  then have eq: "f ?e = g ?e" by simp
  have in_e: "?e \<in> {y<..?a}" "?e \<in> {y<..?b}" using a b by auto
  have at_e: "I ?e \<le> T" "J ?e \<le> S'" "gradient.flow 0 z (I ?e) = gradient.flow 0 w (J ?e)"
    using fi[OF in_e(1)] gi[OF in_e(2)] eq z(6) w(4) by auto
  have zspeed: "0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))" if "t \<le> T" for t
    using z(12,13) that unfolding wall_past_cone_def Let_def by (cases "t \<le> 0") auto
  have wspeed: "0 < Fb (fst (gradient.flow 0 w t)) (snd (gradient.flow 0 w t))" if "t \<le> S'" for t
    using w(10,11) that unfolding wall_past_cone_def Let_def by (cases "t \<le> 0") auto
  have end_eq: "snd (gradient.flow 0 z T) = snd (gradient.flow 0 w S')"
    using z(9,10) w(7,8) same_section by (auto simp: wall_rung_def rung_contains_def split: prod.splits)
  from wall_section_from_common_point[OF z(7) w(5) zspeed wspeed at_e end_eq] z(9) w(7)
  show ?thesis by simp
qed

end

lemma wall_unique_gap_from_signs:
  fixes G :: "real \<Rightarrow> real"
  assumes bracket: "l \<le> a" "a < b" "b \<le> r"
    and continuous: "continuous_on {a..b} G"
    and order: "strict_mono_on {l..r} G"
    and signs: "G a < 0" "0 < G b"
  shows "\<exists>p. a < p \<and> p < b \<and> G p = 0 \<and>
    (\<forall>q\<in>{l..r}. G q = 0 \<longrightarrow> q = p)"
proof -
  obtain p where p: "a \<le> p" "p \<le> b" "G p = 0"
    using IVT'[OF less_imp_le[OF signs(1)] less_imp_le[OF signs(2)]
                  less_imp_le[OF bracket(2)] continuous] by blast
  have inside: "a < p" "p < b" using p signs by (auto simp: le_less)
  have pin: "p \<in> {l..r}" using p bracket by simp
  have unique: "q = p" if q: "q \<in> {l..r}" "G q = 0" for q
  proof (rule linorder_cases[of q p])
    assume "q < p"
    then have "G q < G p" using order q(1) pin by (auto simp: strict_mono_on_def)
    with q(2) p(3) show ?thesis by simp
  next
    assume "q = p" then show ?thesis .
  next
    assume "p < q"
    then have "G p < G q" using order q(1) pin by (auto simp: strict_mono_on_def)
    with q(2) p(3) show ?thesis by simp
  qed
  show ?thesis using inside p(3) unique by blast
qed

end
