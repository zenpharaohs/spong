theory Stable_Connection
  imports Stable_Cone_Check Stable_Fences
begin

definition cone_rung where
  "cone_rung W = (c_exit W, fst (c_y W), snd (c_y W))"

context model
begin

definition prefix_endpoint where "prefix_endpoint z T = gradient.flow 0 z T"

definition saddle_to_rung where
  "saddle_to_rung q R z T \<longleftrightarrow>
    0 \<le> T \<and> {..T} \<subseteq> gradient.existence_ivl 0 z \<and>
    (gradient.flow 0 z \<longlongrightarrow> q) at_bot \<and>
    (\<forall>t\<le>0. fst q < fst (gradient.flow 0 z t)) \<and>
    rung_contains R (gradient.flow 0 z T)"

end

lemma checked_saddle_to_rung:
  assumes cone: "stable_cone_ok A B W"
    and cells: "ascent_cells_ok (asc_A A) (asc_B B) (cone_rung W) cs R"
  shows "\<exists>a b z T.
    fst (c_b W) < b \<and> b < snd (c_b W) \<and> a = pev B b / pev A b \<and>
    model.hessian_det A B a b < 0 \<and>
    model.gradient_flow_field (asc_A A) (asc_B B) (a,b) = 0 \<and>
    model.saddle_to_rung (asc_A A) (asc_B B) (a,b) R z T"
proof -
  interpret F: model "asc_A A" "asc_B B" 0 by unfold_locales
  obtain a b m where root:
    "fst (c_b W) < b" "b < snd (c_b W)" "a = pev B b / pev A b"
    and saddle: "model.hessian_det A B a b < 0" "F.gradient_flow_field (a,b) = 0"
    and e: "a < c_exit W" "0 < m" "fst (c_v W) < snd (c_v W)"
    and speed:
      "\<And>t v. 0 < t \<Longrightarrow> t \<le> c_exit W - a \<Longrightarrow>
      fst (c_v W) \<le> v \<Longrightarrow> v \<le> snd (c_v W) \<Longrightarrow> m * t \<le> F.Fa (a + t) (b + t * v)"
    and low: "\<And>t. 0 < t \<Longrightarrow> t \<le> c_exit W - a \<Longrightarrow>
      0 < F.Fb (a + t) (b + t * fst (c_v W)) - fst (c_v W) * F.Fa (a + t) (b + t * fst (c_v W))"
    and high: "\<And>t. 0 < t \<Longrightarrow> t \<le> c_exit W - a \<Longrightarrow>
      F.Fb (a + t) (b + t * snd (c_v W)) - snd (c_v W) * F.Fa (a + t) (b + t * snd (c_v W)) < 0"
    and exit: "\<And>v. fst (c_v W) \<le> v \<Longrightarrow> v \<le> snd (c_v W) \<Longrightarrow>
      fst (c_y W) \<le> b + (c_exit W - a) * v \<and> b + (c_exit W - a) * v \<le> snd (c_y W)"
    by (rule stable_cone_sound[OF cone]) (rule that)
  from F.positive_cone_launch[OF saddle(2) e(1,3,2) speed low high] obtain z where z:
    "fst z = c_exit W" "b + (c_exit W - a) * fst (c_v W) \<le> snd z"
    "snd z \<le> b + (c_exit W - a) * snd (c_v W)"
    "{..0} \<subseteq> F.gradient.existence_ivl 0 z"
    "(F.gradient.flow 0 z \<longlongrightarrow> (a,b)) at_bot"
    "\<forall>t\<le>0. a < fst (F.gradient.flow 0 z t)" by blast
  have low': "fst (c_y W) \<le> b + (c_exit W - a) * fst (c_v W)"
    using exit[of "fst (c_v W)"] e(3) by simp
  have high': "b + (c_exit W - a) * snd (c_v W) \<le> snd (c_y W)"
    using exit[of "snd (c_v W)"] e(3) by simp
  have initial: "rung_contains (cone_rung W) z"
    using low' high' z by (auto simp: rung_contains_def cone_rung_def intro: order_trans)
  from F.checked_ascent_cells[OF cells] initial obtain T where T:
    "0 \<le> T" "T \<in> F.gradient.existence_ivl 0 z" "rung_contains R (F.gradient.flow 0 z T)"
    unfolding F.rung_reaches_def by blast
  have positive_times: "{0..T} \<subseteq> F.gradient.existence_ivl 0 z"
    using F.gradient.closed_segment_subset_existence_ivl[OF T(2)] T(1)
    by (simp add: closed_segment_eq_real_ivl)
  have "{..T} \<subseteq> F.gradient.existence_ivl 0 z"
  proof
    fix u assume u: "u \<in> {..T}"
    show "u \<in> F.gradient.existence_ivl 0 z"
    proof (cases "u \<le> 0")
      case True
      then show ?thesis by (intro subsetD[OF z(4)]) simp
    next
      case False
      then show ?thesis using u by (intro subsetD[OF positive_times]) auto
    qed
  qed
  with root saddle z T show ?thesis
    by (intro exI[of _ a] exI[of _ b] exI[of _ z] exI[of _ T]) (simp add: F.saddle_to_rung_def)
qed

definition saddle_tail where
  "saddle_tail A B W R g \<longleftrightarrow> (\<exists>a b z T.
    fst (c_b W) < b \<and> b < snd (c_b W) \<and> a = pev B b / pev A b \<and>
    model.hessian_det A B a b < 0 \<and>
    model.gradient_flow_field (asc_A A) (asc_B B) (a,b) = 0 \<and>
    model.saddle_to_rung (asc_A A) (asc_B B) (a,b) R z T \<and>
    model.prefix_endpoint (asc_A A) (asc_B B) z T = (fst R, g (fst R)) \<and>
    (\<forall>x\<ge>fst R. (x, g x) \<in> chart_domain A B \<and>
      (g has_real_derivative ascent_slope A B x (g x)) (at x)))"

lemma ascent_chart_positive_time:
  assumes "(x,y) \<in> chart_domain A B"
  shows "0 < 2 * chart_den A B (x,y)"
    "model.gradient_flow_field (asc_A A) (asc_B B) (x,y) =
       (2 * chart_den A B (x,y)) *\<^sub>R (1,ascent_slope A B x y)"
proof -
  show pos: "0 < 2 * chart_den A B (x,y)" using assms by (simp add: chart_domain_def)
  have x: "0 < x" using assms by (simp add: chart_domain_def)
  have slope: "ascent_slope A B x y = chart_num A B (x,y) / (2 * chart_den A B (x,y))"
    using chart_slope[of "(x,y)" A B] x by (simp add: chart_field_def)
  have fs: "model.gradient_flow_field (asc_A A) (asc_B B) (x,y) =
      (2 * chart_den A B (x,y), chart_num A B (x,y))"
    by (simp add: model.gradient_flow_field_def planar_field.Fa_def planar_field.Fb_def
      pev_pder_smul chart_den_def chart_num_def algebra_simps)
  have "2 * chart_den A B (x,y) * (chart_num A B (x,y) / (2 * chart_den A B (x,y))) =
      chart_num A B (x,y)" using pos by simp
  then show "model.gradient_flow_field (asc_A A) (asc_B B) (x,y) =
       (2 * chart_den A B (x,y)) *\<^sub>R (1,ascent_slope A B x y)"
    unfolding fs slope scaleR_prod_def by simp

qed

theorem checked_saddle_pin:
  assumes cone: "stable_cone_ok A B W"
    and cells: "ascent_cells_ok (asc_A A) (asc_B B) (cone_rung W) cs (x,lo,hi)"
    and pin: "pin_strip_ok A B x lo hi l u r s rl ru"
  shows "\<exists>rho g. saddle_tail A B W (x,lo,hi) g \<and>
    rl \<le> rho \<and> rho \<le> ru \<and> pev (pder A) rho = 0 \<and> (g \<longlongrightarrow> rho) at_top"
proof -
  interpret F: model "asc_A A" "asc_B B" 0 by unfold_locales
  from checked_saddle_to_rung[OF cone cells] obtain a b z T where source:
    "fst (c_b W) < b" "b < snd (c_b W)" "a = pev B b / pev A b"
    "model.hessian_det A B a b < 0" "F.gradient_flow_field (a,b) = 0"
    "F.saddle_to_rung (a,b) (x,lo,hi) z T" by blast
  let ?q = "F.gradient.flow 0 z T"
  from source(6) have q: "fst ?q = x" "lo \<le> snd ?q" "snd ?q \<le> hi"
    by (simp_all add: F.saddle_to_rung_def rung_contains_def)
  from continued_pin_strip[OF pin q(2,3)] obtain rho g where g:
    "rl \<le> rho" "rho \<le> ru" "pev (pder A) rho = 0" "g x = snd ?q"
    "\<And>t. x \<le> t \<Longrightarrow> g t \<in> {l..u}"
    "\<And>t. x \<le> t \<Longrightarrow> (g has_real_derivative ascent_slope A B t (g t)) (at t)"
    "(g \<longlongrightarrow> rho) at_top" by blast
  have x: "0 < x" using pin by (simp add: pin_strip_ok_def)
  have dom: "(t,g t) \<in> chart_domain A B" if t: "x \<le> t" for t
    unfolding chart_domain_def
    using chart_den_positive[OF _ checked_pin_geometry(1)[OF pin t g(5)[OF t]]] t x by auto
  have "saddle_tail A B W (x,lo,hi) g" unfolding saddle_tail_def
    by (intro exI[of _ a] exI[of _ b] exI[of _ z] exI[of _ T])
      (use source q g dom in \<open>auto simp: F.prefix_endpoint_def prod_eq_iff\<close>)
  with g show ?thesis by blast
qed

theorem checked_saddle_diagonal:
  assumes cone: "stable_cone_ok A B W"
    and cells: "ascent_cells_ok (asc_A A) (asc_B B) (cone_rung W) cs (x,lo,hi)"
    and diag: "diagonal_quadrant_ok A B x lo hi x0 y0 d c"
  shows "\<exists>g. saddle_tail A B W (x,lo,hi) g \<and>
    filterlim g at_top at_top \<and> ((\<lambda>t. g t - sqrt d * t) \<longlongrightarrow> c) at_top"
proof -
  interpret F: model "asc_A A" "asc_B B" 0 by unfold_locales
  from checked_saddle_to_rung[OF cone cells] obtain a b z T where source:
    "fst (c_b W) < b" "b < snd (c_b W)" "a = pev B b / pev A b"
    "model.hessian_det A B a b < 0" "F.gradient_flow_field (a,b) = 0"
    "F.saddle_to_rung (a,b) (x,lo,hi) z T" by blast
  let ?q = "F.gradient.flow 0 z T"
  from source(6) have q: "fst ?q = x" "lo \<le> snd ?q" "snd ?q \<le> hi"
    by (simp_all add: F.saddle_to_rung_def rung_contains_def)
  from continued_diagonal_quadrant[OF diag q(2,3)] obtain g where g:
    "g x = snd ?q" "\<And>t. x \<le> t \<Longrightarrow> y0 \<le> g t"
    "\<And>t. x \<le> t \<Longrightarrow> (g has_real_derivative ascent_slope A B t (g t)) (at t)"
    "filterlim g at_top at_top" "((\<lambda>t. g t - sqrt d * t) \<longlongrightarrow> c) at_top" by blast
  have x: "0 < x" using diag by (auto simp: diagonal_quadrant_ok_def)
  have dom: "(t,g t) \<in> chart_domain A B" if t: "x \<le> t" for t
  proof -
    have "0 < pev A (g t) - pev B (g t) / t"
      using checked_diagonal_geometry(1)[OF diag g(2)[OF t]]
        checked_diagonal_geometry(3)[OF diag t g(2)[OF t]]
      by (meson less_trans zero_less_mult_iff zero_less_numeral not_less_iff_gr_or_eq)
    with x t show ?thesis
      unfolding chart_domain_def using chart_den_positive[of t A "g t" B] by auto
  qed
  have "saddle_tail A B W (x,lo,hi) g" unfolding saddle_tail_def
    by (intro exI[of _ a] exI[of _ b] exI[of _ z] exI[of _ T])
      (use source q g dom in \<open>auto simp: F.prefix_endpoint_def prod_eq_iff\<close>)
  with g show ?thesis by blast
qed

end
