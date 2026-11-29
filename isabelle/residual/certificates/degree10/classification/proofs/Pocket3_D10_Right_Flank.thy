theory Pocket3_D10_Right_Flank
  imports "Spong_Pocket3_D10_Exclusions.Pocket3_D10_Exclusions"
begin

definition backbone_derivative_num where
  "backbone_derivative_num A B = psub (pmul (pder B) A) (pmul B (pder A))"

lemma right_flank_backbone_decreasing:
  "neg_on 8 (backbone_derivative_num design_A (smul (-1) design_B))
    (590/10^7) (66/1000000)"
  "neg_on 8 (backbone_derivative_num design_A design_B)
    (388379/100000000) (43/10000)"
  "neg_on 8 (backbone_derivative_num design_A (smul (-1) design_B))
    (7021/31250) (1/4)"
  unfolding backbone_derivative_num_def design_A_def design_B_def weight_def g_def moment_def
  by eval+

lemma target_geometry:
  "pos_on 4 (pder design_A) (590/10^7) (591/10^7)"
  "pos_on 4 (pder design_A) (388379/100000000) (19419/5000000)"
  "pos_on 4 (pder design_A) (7021/31250) (22467201/100000000)"
  "pos_on 4 (smul (-1) design_B) (590/10^7) (591/10^7)"
  "pos_on 4 design_B (388379/100000000) (19419/5000000)"
  "pos_on 4 (smul (-1) design_B) (7021/31250) (22467201/100000000)"
  "pos_on 8 design_A (590/10^7) (25019/100000000)"
  "pos_on 8 design_A (388379/100000000) (800059/50000000)"
  "pos_on 8 design_A (7021/31250) (63966519/62500000)"
  unfolding design_A_def design_B_def weight_def g_def moment_def
  by eval+

lemma right_flank_caps:
  "pos_on 4 (psub (smul (-1) design_B) (smul (10^25) design_A)) (590/10^7) (591/10^7)"
  "pos_on 4 (psub design_B (smul (6*10^17) design_A)) (388379/100000000) (19419/5000000)"
  "pos_on 4 (psub (smul (-1) design_B) (smul 360000 design_A)) (7021/31250) (22467201/100000000)"
  "pos_on 8 (psub (smul (10^25) design_A) (smul (-1) design_B)) (66/1000000) (25019/100000000)"
  "pos_on 8 (psub (smul (6*10^17) design_A) design_B) (43/10000) (800059/50000000)"
  "pos_on 8 (psub (smul 360000 design_A) (smul (-1) design_B)) (1/4) (63966519/62500000)"
  unfolding design_A_def design_B_def weight_def g_def moment_def
  by eval+

lemma right_flank_backbone_bound:
  assumes lo: "lo \<le> t" and hi: "t \<le> hi" and y: "t < y" "y \<le> r"
    and cuts: "hi \<le> cut" "cut \<le> r"
    and A: "pos_on 8 A lo r"
    and m: "neg_on 8 (backbone_derivative_num A B) lo cut"
    and cap: "pos_on 4 (psub B (smul h A)) lo hi"
      "pos_on 8 (psub (smul h A) B) cut r"
  shows "pev B y / pev A y < pev B t / pev A t"
proof (cases "y \<le> cut")
  case True
  show ?thesis
  proof (rule DERIV_neg_imp_decreasing[OF y(1)])
    fix v assume v: "t \<le> v" "v \<le> y"
    then have vc: "lo \<le> v" "v \<le> cut" "v \<le> r" using lo True y by auto
    have pos: "0 < pev A v" by (rule pos_on_sound[OF A vc(1,3)])
    let ?N = "pev (pder B) v * pev A v - pev B v * pev (pder A) v"
    from neg_on_sound[OF m vc(1,2)] have "?N < 0" by (simp add: backbone_derivative_num_def)
    then have "?N / (pev A v)^2 < 0"
      using pos by (intro divide_neg_pos) simp_all
    moreover have "((\<lambda>u. pev B u / pev A u) has_real_derivative ?N / (pev A v)^2) (at v)"
      using DERIV_divide[OF pev_pder[of B v] pev_pder[of A v] less_imp_neq[OF pos, symmetric]]
      by (simp add: mult.commute power2_eq_square)
    ultimately show "\<exists>d. ((\<lambda>u. pev B u / pev A u) has_real_derivative d) (at v) \<and> d < 0" by blast
  qed
next
  case False
  have At: "0 < pev A t" by (rule pos_on_sound[OF A lo]) (use hi cuts in linarith)
  have Ay: "0 < pev A y" by (rule pos_on_sound[OF A _ y(2)]) (use lo y in linarith)
  from pos_on_sound[OF cap(1) lo hi] At have h: "h < pev B t / pev A t"
    by (simp add: less_divide_eq)
  have cy: "cut \<le> y" using False by simp
  from pos_on_sound[OF cap(2) cy y(2)] Ay have "pev B y / pev A y < h"
    by (simp add: divide_less_eq)
  with h show ?thesis by simp
qed

datatype flank_side = Amplitude | Lower_B | Upper_B

context model
begin

interpretation backward: model "smul (-1) pA" "smul (-1) pB" "-C" .

lemma negated_loss [simp]: "backward.L x y = - L x y"
  by (simp add: backward.L_def L_def algebra_simps)

lemma reversed_time_orbit:
  assumes orb: "orbit_on UNIV a b"
  shows "backward.orbit_on I (\<lambda>u. a (-u)) (\<lambda>u. b (-u))"
proof (unfold backward.orbit_on_def, intro ballI conjI)
  fix u :: real assume "u \<in> I"
  from orb have a: "(a has_real_derivative Fa (a (-u)) (b (-u))) (at (-u))"
    and b: "(b has_real_derivative Fb (a (-u)) (b (-u))) (at (-u))"
    by (simp_all add: orbit_on_def Fa_def Fb_def)
  have minus: "((\<lambda>u::real. -u) has_real_derivative -1) (at u)"
    by (rule DERIV_minus[OF DERIV_ident])
  show "((\<lambda>u. a (-u)) has_real_derivative
    2 * pev (smul (-1) pB) (b (-u)) - 2 * a (-u) * pev (smul (-1) pA) (b (-u))) (at u)"
    using DERIV_chain2[OF a minus] by (simp add: Fa_def algebra_simps)
  show "((\<lambda>u. b (-u)) has_real_derivative
    2 * a (-u) * pev (pder (smul (-1) pB)) (b (-u)) -
       (a (-u))^2 * pev (pder (smul (-1) pA)) (b (-u))) (at u)"
    using DERIV_chain2[OF b minus] by (simp add: Fb_def wall_pder_smul algebra_simps)
qed

text \<open>On the far side of the target, a downward-sloping backbone and the
  b-nullcline at the saddle form a backward trapping region. The loss band
  excludes the corner at the target saddle and the far wall at the B root.\<close>

lemma right_flank_traps_backward:
  assumes orb: "orbit_on UNIV a b" and times: "s \<le> T"
    and right: "t \<le> b T" "b T \<le> r" "x \<le> a T"
    and lower: "L x t < L (a T) (b T)" and upper: "L (a s) (b s) < C"
    and pos: "0 < x" "0 < pev (pder pA) t"
    and nullcline: "2 * pev (pder pB) t = x * pev (pder pA) t"
    and far: "pev pB r = 0" "0 \<le> pev pA r"
    and flank: "\<And>y. t < y \<Longrightarrow> y \<le> r \<Longrightarrow> pev pB y < x * pev pA y"
  shows "t \<le> b s"
proof -
  let ?J = "{Amplitude,Lower_B,Upper_B}"
  let ?u = "\<lambda>j. if j = Amplitude then -1 else 0"
  let ?v = "\<lambda>j. if j = Amplitude then 0 else if j = Lower_B then -1 else 1"
  let ?w = "\<lambda>j. if j = Amplitude then x else if j = Lower_B then t else -r"
  let ?a = "\<lambda>u. a (-u)"
  let ?b = "\<lambda>u. b (-u)"
  have all: "?u Lower_B * ?a (-s) + ?v Lower_B * ?b (-s) + ?w Lower_B \<le> 0"
  proof (rule backward.level_band_cell[where J = ?J and \<alpha> = "?u" and \<beta> = "?v"
      and \<gamma> = "?w" and j = Lower_B and ?t0.0 = "-T" and T = "-s",
      OF _ reversed_time_orbit[OF orb] _ order_refl order_refl _ _ _ order_refl])
    show "finite ?J" by simp
    show "Lower_B \<in> ?J" by simp
    show "-T \<le> -s" using times by simp
    fix j assume "j \<in> ?J"
    then show "?u j * ?a (-T) + ?v j * ?b (-T) + ?w j \<le> 0" using right by auto
  next
    fix j p q assume "j \<in> ?J"
      and band: "backward.L (?a (-s)) (?b (-s)) \<le> backward.L p q"
        "backward.L p q \<le> backward.L (?a (-T)) (?b (-T))"
      and cell: "\<And>k. k \<in> ?J \<Longrightarrow> ?u k * p + ?v k * q + ?w k \<le> 0"
      and edge: "?u j * p + ?v j * q + ?w j = 0"
    have state: "x \<le> p" "t \<le> q" "q \<le> r"
      using cell[of Amplitude] cell[of Lower_B] cell[of Upper_B] by simp_all
    have H: "L x t < L p q" "L p q < C" using band lower upper by simp_all
    have no_corner: "p \<noteq> x \<or> q \<noteq> t" using H(1) by auto
    have no_far: "q \<noteq> r"
    proof
      assume qr: "q = r"
      have "p^2 * pev pA r < 0" using H(2) qr far by (simp add: L_def)
      moreover have "0 \<le> p^2 * pev pA r" using far by simp
      ultimately show False by simp
    qed
    have inward: "0 < ?u j * Fa p q + ?v j * Fb p q"
    proof (cases j)
      case Amplitude
      with edge have "p = x" by simp
      with state no_corner have "t < q" by auto
      from flank[OF this state(3)] Amplitude \<open>p = x\<close> show ?thesis
        by (simp add: Fa_def)
    next
      case Lower_B
      with edge have "q = t" by simp
      with state no_corner have xp: "x < p" by auto
      have "0 < p * pev (pder pA) t * (p-x)" using xp pos by simp
      also have "p * pev (pder pA) t * (p-x) = - Fb p t"
        unfolding Fb_def using nullcline by (simp add: power2_eq_square algebra_simps)
      finally show ?thesis using Lower_B \<open>q = t\<close> by simp
    next
      case Upper_B
      with edge no_far show ?thesis by simp
    qed
    show "?u j * (2 * pev (smul (-1) pB) q - 2 * p * pev (smul (-1) pA) q) +
        ?v j * (2 * p * pev (pder (smul (-1) pB)) q - p\<^sup>2 * pev (pder (smul (-1) pA)) q) < 0"
      using inward by (simp add: Fa_def Fb_def wall_pder_smul algebra_simps)
  qed
  from all show ?thesis by simp
qed


lemma cannot_return_below_target:
  assumes orb: "orbit_on UNIV a b" and time: "s \<le> T" and start: "t \<le> b s"
    and outside: "\<And>u. t \<le> b u \<Longrightarrow> a u < x"
    and roof: "\<And>u. L (a u) (b u) < C"
    and data: "0 \<le> pev pA t" "0 < pev pB t" "0 < pev (pder pA) t"
    and nullcline: "2 * pev (pder pB) t = x * pev (pder pA) t"
  shows "t \<le> b T"
proof -
  let ?v = "\<lambda>u. t - b u"
  let ?D = "\<lambda>u. -Fb (a u) (b u)"
  have d: "(?v has_real_derivative ?D u) (at u)" for u
  proof -
    from orb have "(b has_real_derivative Fb (a u) (b u)) (at u)"
      by (simp add: orbit_on_def Fb_def)
    then show ?thesis using DERIV_diff[OF DERIV_const] by force
  qed
  have inwards: "?D u < 0" if "b u = t" for u
  proof -
    from outside[of u] that have ax: "a u < x" by simp
    have a: "0 < a u"
    proof (rule ccontr)
      assume "\<not> 0 < a u"
      then have "a u * pev pB t \<le> 0" using data(2) by (simp add: mult_le_0_iff)
      moreover have "0 \<le> (a u)^2 * pev pA t" using data(1) by simp
      moreover from roof[of u] that have "C - 2 * a u * pev pB t + (a u)^2 * pev pA t < C"
        by (simp add: L_def)
      ultimately show False by linarith
    qed
    have "0 < a u * pev (pder pA) t * (x-a u)" using a ax data(3) by simp
    also have "a u * pev (pder pA) t * (x-a u) = Fb (a u) t"
      unfolding Fb_def using nullcline by (simp add: power2_eq_square algebra_simps)
    finally show ?thesis using that by simp
  qed
  let ?f = "\<lambda>j::unit. ?v"
  let ?f' = "\<lambda>j::unit. ?D"
  have fin: "finite ({()}::unit set)" and mem: "() \<in> {()}" by simp_all
  have der: "(?f j has_real_derivative ?f' j u) (at u)"
    if "j \<in> {()}" "s \<le> u" "u \<le> T" for j u by (rule d)
  have init: "?f j s \<le> 0" if "j \<in> {()}" for j using start by simp
  have inward': "?f' j u < 0"
    if "j \<in> {()}" "s \<le> u" "u < T" "?f j u = 0"
      "\<And>k. k \<in> {()} \<Longrightarrow> ?f k u \<le> 0" for j u
    using that inwards[of u] by simp
  from Fence.barriers[OF fin der init inward' mem time order_refl]
  show ?thesis by simp
qed

end

context
  fixes A B :: "real list" and p C :: real
begin

interpretation F: model "smul p A" B C .

lemma checked_right_flank_barrier:
  assumes p: "0 < p" and t: "lo \<le> t" "t \<le> hi"
    and root: "pev B r = 0" "hi < r" "r \<le> rmax"
    and cuts: "hi \<le> cut" "cut \<le> rmax"
    and poly: "pos_on 8 A lo rmax" "pos_on 4 (pder A) lo hi"
      "pos_on 4 B lo hi" "neg_on 8 (backbone_derivative_num A B) lo cut"
      "pos_on 4 (psub B (smul h A)) lo hi" "pos_on 8 (psub (smul h A) B) cut rmax"
    and saddle: "F.Fa x t = 0" "F.Fb x t = 0"
    and orb: "F.orbit_on UNIV a b" and time: "s \<le> T"
    and right: "t \<le> b T" "b T \<le> r" "x \<le> a T"
    and losses: "F.L x t < F.L (a T) (b T)" "F.L (a s) (b s) < C"
  shows "t \<le> b s"
proof -
  have tr: "t \<le> rmax" and lr: "lo \<le> r" using t root by linarith+
  have At: "0 < pev A t" by (rule pos_on_sound[OF poly(1) t(1) tr])
  have Bt: "0 < pev B t" by (rule pos_on_sound[OF poly(3) t])
  have scale: "0 < p * pev A t" by (rule mult_pos_pos[OF p At])
  have eq: "pev B t = x * (p * pev A t)" using saddle(1) by (simp add: F.Fa_def)
  have xt: "x = pev B t / (p * pev A t)" using eq[symmetric] by (simp only: nonzero_eq_divide_eq[OF less_imp_neq[OF scale, symmetric]])
  have x: "0 < x" using xt scale Bt by simp
  have slope: "0 < pev (pder (smul p A)) t"
    using pos_on_sound[OF poly(2) t] p by (simp add: wall_pder_smul)
  have nullcline: "2 * pev (pder B) t = x * pev (pder (smul p A)) t"
  proof -
    have "x * (2 * pev (pder B) t - x * pev (pder (smul p A)) t) = 0"
      using saddle(2) by (simp add: F.Fb_def power2_eq_square algebra_simps)
    with x show ?thesis by simp
  qed
  have Ar: "0 \<le> pev (smul p A) r"
    using pos_on_sound[OF poly(1) lr root(3)] p by simp
  have flank: "pev B y < x * pev (smul p A) y" if ty: "t < y" "y \<le> r" for y
  proof -
    have ly: "lo \<le> y" and ry: "y \<le> rmax" using ty t root by linarith+
    have Ay: "0 < pev A y" by (rule pos_on_sound[OF poly(1) ly ry])
    from right_flank_backbone_bound[OF t ty(1) ry cuts poly(1,4,5,6)] Ay
    have "pev B y < (pev B t / pev A t) * pev A y" by (simp add: divide_less_eq)
    also have "pev B t / pev A t = x * p"
      using eq At by (simp add: divide_eq_eq mult.assoc)
    finally show ?thesis by (simp add: mult.assoc)
  qed
  show ?thesis
    by (rule F.right_flank_traps_backward[OF orb time right losses x slope nullcline root(1) Ar flank])
qed

end

context model
begin

lemma connecting_flow_above_target:
  assumes global: "gradient.existence_ivl 0 z = UNIV"
    and moving: "z \<noteq> target"
    and lim: "(gradient.flow 0 z \<longlongrightarrow> target) at_top"
  shows "L (fst target) (snd target) < L (fst (gradient.flow 0 z T)) (snd (gradient.flow 0 z T))"
proof -
  let ?q = "gradient.flow 0 z"
  let ?E = "\<lambda>u. L (fst (?q u)) (snd (?q u))"
  let ?a = "fst \<circ> ?q"
  let ?b = "snd \<circ> ?q"
  have nz: "gradient_flow_field z \<noteq> 0"
  proof
    assume zero: "gradient_flow_field z = 0"
    have "?q = (\<lambda>_. z)" by (rule ext) (rule gradient_flow_stationary[OF zero])
    with lim moving show False by (simp add: tendsto_const_iff)
  qed
  have field: "gradient_flow_field (?q u) \<noteq> 0" for u
  proof
    assume zero: "gradient_flow_field (?q u) = 0"
    have mem: "u \<in> gradient.existence_ivl 0 z" "u + (-u) \<in> gradient.existence_ivl 0 z"
      by (simp_all add: global)
    from gradient_flow_rebase[OF mem] gradient_flow_stationary[OF zero, of 0 "-u"]
    have "z = ?q u" by simp
    with zero nz show False by simp
  qed
  have mono: "?E v \<le> ?E u" if "u \<le> v" for u v
    by (rule loss_antimono[OF gradient_flow_orbit[of "{u..v}" 0 z] order_refl that order_refl]) (simp add: global)
  have limE: "(?E \<longlongrightarrow> L (fst target) (snd target)) at_top"
  proof -
    have a: "((\<lambda>u. fst (?q u)) \<longlongrightarrow> fst target) at_top"
      and b: "((\<lambda>u. snd (?q u)) \<longlongrightarrow> snd target) at_top"
      using tendsto_fst[OF lim] tendsto_snd[OF lim] by simp_all
    have A: "((\<lambda>u. pev pA (snd (?q u))) \<longlongrightarrow> pev pA (snd target)) at_top"
      and B: "((\<lambda>u. pev pB (snd (?q u))) \<longlongrightarrow> pev pB (snd target)) at_top"
      by (rule isCont_tendsto_compose[OF pev_cont b])+
    show ?thesis unfolding L_def by (intro tendsto_intros a A B)
  qed
  have lower: "L (fst target) (snd target) \<le> ?E (T+1)"
    by (rule tendsto_le[OF _ tendsto_const limE])
       (simp, rule eventually_at_top_linorderI[of "T+1"], intro mono)
  have lt: "T < T+1" by simp
  have strict: "- ?E T < - ?E (T+1)"
  proof (rule DERIV_pos_imp_increasing[OF lt])
    fix u assume u: "T \<le> u" "u \<le> T+1"
    have orb: "orbit_on {T..T+1} ?a ?b"
      using gradient_flow_orbit[of "{T..T+1}" 0 z] by (simp add: global comp_def)
    have "u \<in> {T..T+1}" using u by simp
    note der = DERIV_minus[OF dissipation[OF orb this]]
    let ?D = "(Fa (?a u) (?b u))^2 + (Fb (?a u) (?b u))^2"
    have "0 < ?D" using field[of u]
      by (auto simp: gradient_flow_field_def comp_def zero_prod_def add_pos_nonneg add_nonneg_pos)
    moreover have "((\<lambda>u. - ?E u) has_real_derivative ?D) (at u)"
      using der by (simp add: comp_def Fa_def Fb_def add.commute)
    ultimately show "\<exists>d. ((\<lambda>u. - ?E u) has_real_derivative d) (at u) \<and> 0 < d" by blast
  qed
  from lower strict show ?thesis by linarith
qed

end

context
  fixes A B :: "real list" and p C orientation :: real
begin

interpretation F: model "smul p A" B C .
interpretation S: model "smul p A" "smul orientation B" C .

theorem no_right_approach:
  assumes p: "0 < p" and sign: "orientation = 1 \<or> orientation = -1"
    and t: "lo \<le> t" "t \<le> hi"
    and root: "pev B r = 0" "hi < r" "r \<le> rmax"
    and cuts: "hi \<le> cut" "cut \<le> rmax"
    and poly: "pos_on 8 A lo rmax" "pos_on 4 (pder A) lo hi"
      "pos_on 4 (smul orientation B) lo hi" "neg_on 8 (backbone_derivative_num A (smul orientation B)) lo cut"
      "pos_on 4 (psub (smul orientation B) (smul h A)) lo hi"
      "pos_on 8 (psub (smul h A) (smul orientation B)) cut rmax"
    and global: "F.gradient.existence_ivl 0 z = UNIV"
    and endpoints: "(F.gradient.flow 0 z \<longlongrightarrow> (0,u)) at_bot"
      "(F.gradient.flow 0 z \<longlongrightarrow> (x,t)) at_top"
      "z \<noteq> (0,u)" "z \<noteq> (x,t)" "u < t" "F.gradient_flow_field (x,t) = 0"
  shows "\<not> (t \<le> snd (F.gradient.flow 0 z T) \<and>
    orientation * x \<le> orientation * fst (F.gradient.flow 0 z T))"
  and "t \<le> snd (F.gradient.flow 0 z s) \<Longrightarrow> s \<le> T \<Longrightarrow>
    t \<le> snd (F.gradient.flow 0 z T)"
proof -
  let ?q = "F.gradient.flow 0 z"
  let ?a = "\<lambda>u. fst (?q u)"
  let ?b = "\<lambda>u. snd (?q u)"
  let ?sa = "\<lambda>u. orientation * ?a u"
  have orb: "S.orbit_on UNIV ?sa ?b"
    by (rule signed_amplitude_orbit[OF sign F.gradient_flow_orbit]) (simp add: global)
  have sroot: "pev (smul orientation B) r = 0" using root(1) by simp
  have critical: "S.Fa (orientation * x) t = 0" "S.Fb (orientation * x) t = 0"
    using endpoints(6) sign by (auto simp: F.gradient_flow_field_def F.Fa_def F.Fb_def S.Fa_def S.Fb_def
      planar_field.Fb_def wall_pder_smul zero_prod_def power2_eq_square algebra_simps)
  have roof_all: "F.L (?a v) (?b v) < C" for v
    by (rule F.past_roof_strict[OF _ endpoints(1,3)]) (simp_all add: global)

  have exclusion: "\<not> (t \<le> ?b T \<and> orientation * x \<le> ?sa T)" for T
  proof
    assume right: "t \<le> ?b T \<and> orientation * x \<le> ?sa T"
    have bl: "(?b \<longlongrightarrow> u) at_bot" using tendsto_snd[OF endpoints(1)] by simp
    have ev: "eventually (\<lambda>s. ?b s < t) at_bot" by (rule order_tendstoD(2)[OF bl endpoints(5)])
    from ev obtain H where H: "\<And>s. s \<le> H \<Longrightarrow> ?b s < t"
      unfolding eventually_at_bot_linorder by blast
    let ?s = "min T H"
    have early: "?b ?s < t" by (rule H) simp
    have roof: "S.L (?sa ?s) (?b ?s) < C"
      using roof_all[of ?s] by (simp add: signed_amplitude_loss[OF sign])
    have upper: "?b T \<le> r"
    proof (rule ccontr)
      assume "\<not> ?b T \<le> r"
      then have rT: "r \<le> ?b T" by simp
      have tr: "t < r" using t(2) root(2) by linarith
      have lr: "lo \<le> r" using t(1) tr by linarith
      have sr: "?b ?s \<le> r" using early tr by linarith
      have cont: "continuous_on {?s..T} ?b"
        using F.gradient_flow_orbit[of "{?s..T}" 0 z]
        by (auto simp: global F.orbit_on_def intro!: continuous_at_imp_continuous_on DERIV_isCont)
      have sT: "?s \<le> T" by simp
      from IVT'[OF sr rT sT cont] obtain v where br: "?b v = r" by blast
      have A: "0 \<le> pev (smul p A) r" using p pos_on_sound[OF poly(1) lr root(3)] by simp
      have "0 \<le> (?a v)^2 * pev (smul p A) r" using A by simp
      moreover have "(?a v)^2 * pev (smul p A) r < 0"
        using roof_all[of v] br root(1) by (simp add: F.L_def)
      ultimately show False by simp
    qed
    have "F.L x t < F.L (?a T) (?b T)"
      using F.connecting_flow_above_target[OF global endpoints(4,2), of T] by simp
    then have target: "S.L (orientation * x) t < S.L (?sa T) (?b T)"
      by (simp add: signed_amplitude_loss[OF sign])
    from right upper have rect: "t \<le> ?b T" "?b T \<le> r" "orientation * x \<le> ?sa T" by simp_all
    have "?s \<le> T" by simp
    from checked_right_flank_barrier[OF p t sroot root(2,3) cuts poly critical orb this rect target roof]
      early show False by simp
  qed
  show "\<not> (t \<le> ?b T \<and> orientation * x \<le> ?sa T)" by (rule exclusion)
  show "t \<le> ?b T" if start: "t \<le> ?b s" and time: "s \<le> T"
  proof -
    have out: "?sa v < orientation * x" if "t \<le> ?b v" for v
      using exclusion[of v] that by auto
    have roof: "S.L (?sa v) (?b v) < C" for v
      using roof_all[of v] by (simp add: signed_amplitude_loss[OF sign])
    have "t \<le> rmax" using t root by linarith
    then have A: "0 < pev (smul p A) t"
      using t(1) p pos_on_sound[OF poly(1)] by simp
    have B: "0 < pev (smul orientation B) t" by (rule pos_on_sound[OF poly(3) t])
    have Ap: "0 < pev (pder (smul p A)) t"
      using pos_on_sound[OF poly(2) t] p by (simp add: wall_pder_smul)
    have eq: "pev (smul orientation B) t = (orientation * x) * pev (smul p A) t"
      using critical(1) by (simp add: S.Fa_def)
    have "0 < (orientation * x) * pev (smul p A) t" using B by (simp only: eq)
    then have x: "0 < orientation * x" by (rule zero_less_mult_pos2[OF _ A])
    have nullcline: "2 * pev (pder (smul orientation B)) t = (orientation * x) * pev (pder (smul p A)) t"
    proof -
      have "(orientation * x) * (2 * pev (pder (smul orientation B)) t -
        (orientation * x) * pev (pder (smul p A)) t) = 0"
        using critical(2) by (simp add: S.Fb_def power2_eq_square algebra_simps)
      then have "orientation * x = 0 \<or>
        2 * pev (pder (smul orientation B)) t -
          (orientation * x) * pev (pder (smul p A)) t = 0"
        by (simp only: mult_eq_0_iff)
      with less_imp_neq[OF x, symmetric] show ?thesis by (simp only: eq_iff_diff_eq_0[symmetric]) blast
    qed
    show ?thesis
      by (rule S.cannot_return_below_target[OF orb time start out roof less_imp_le[OF A] B Ap nullcline])
  qed
qed

end

lemma right_flank_cut_order:
  "(591/10^7::real) \<le> 66/1000000" "(66/1000000::real) \<le> 25019/100000000"
  "(19419/5000000::real) \<le> 43/10000" "(43/10000::real) \<le> 800059/50000000"
  "(22467201/100000000::real) \<le> 1/4" "(1/4::real) \<le> 63966519/62500000"
  by eval+

lemmas wall1_no_right_approach = no_right_approach[
  OF _ pocket_signs(1) _ _ _ _ _ right_flank_cut_order(1,2)
    target_geometry(7,1,4) right_flank_backbone_decreasing(1) right_flank_caps(1,4)]

lemma smul_unit: "smul (1::real) P = P"
  by (induction P) simp_all

lemmas wall2_no_right_approach = no_right_approach[
  where orientation=1, simplified smul_unit,
  OF _ pocket_signs(2) _ _ _ _ _ right_flank_cut_order(3,4)
    target_geometry(8,2,5) right_flank_backbone_decreasing(2) right_flank_caps(2,5)]

lemmas wall3_no_right_approach = no_right_approach[
  OF _ pocket_signs(1) _ _ _ _ _ right_flank_cut_order(5,6)
    target_geometry(9,3,6) right_flank_backbone_decreasing(3) right_flank_caps(3,6)]

end
