theory Wall_Parameter
  imports Wall_Identity Wall_Variation
begin

section \<open>Transport enclosures\<close>

context model
begin

definition wall_reaches_in where
  "wall_reaches_in P R S \<longleftrightarrow>
    (\<forall>z. wall_rung R z \<longrightarrow> (\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 z \<and>
      wall_rung S (gradient.flow 0 z T) \<and>
      (\<forall>t\<in>{0<..T}. P (gradient.flow 0 z t))))"

lemma wall_reaches_in_link:
  "rung_subset R S \<Longrightarrow> wall_reaches_in P R S"
  unfolding wall_reaches_in_def wall_rung_def
  by (intro allI impI exI[of _ 0])
     (simp add: rung_subset_sound gradient.existence_ivl_initial_time)

lemma wall_reaches_in_trans:
  assumes "wall_reaches_in P R S" "wall_reaches_in Q S U"
  shows "wall_reaches_in (\<lambda>z. P z \<or> Q z) R U"
proof (unfold wall_reaches_in_def, intro allI impI)
  fix z assume rz: "wall_rung R z"
  let ?w = "gradient.flow 0 z"
  from assms(1) rz obtain t where t: "0 \<le> t" "t \<in> gradient.existence_ivl 0 z"
    "wall_rung S (?w t)" and pt: "\<And>u. u \<in> {0<..t} \<Longrightarrow> P (?w u)"
    unfolding wall_reaches_in_def by blast
  let ?v = "gradient.flow 0 (?w t)"
  from assms(2) t(3) obtain s where s: "0 \<le> s" "s \<in> gradient.existence_ivl 0 (?w t)"
    "wall_rung U (?v s)" and qs: "\<And>u. u \<in> {0<..s} \<Longrightarrow> Q (?v u)"
    unfolding wall_reaches_in_def by blast
  from ascent_flow_compose[OF t(2) s(2)] s(3)
  have ending: "t+s \<in> gradient.existence_ivl 0 z" "wall_rung U (?w (t+s))" by auto
  have total: "0 \<le> t+s" using t(1) s(1) by simp
  have seg: "{0..t+s} \<subseteq> gradient.existence_ivl 0 z"
    using gradient.closed_segment_subset_existence_ivl[OF ending(1)] total
    by (simp add: closed_segment_eq_real_ivl)
  have together: "P (?w u) \<or> Q (?w u)" if u: "u \<in> {0<..t+s}" for u
  proof (cases "u \<le> t")
    case True then show ?thesis using u by (auto intro: pt)
  next
    case False
    then have "u - t \<in> {0<..s}" using u by simp
    note right = qs[OF this]
    have "t + (u-t) \<in> gradient.existence_ivl 0 z" using seg u by auto
    from right gradient_flow_rebase[OF t(2) this] show ?thesis by simp
  qed
  show "\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 z \<and> wall_rung U (?w T) \<and>
    (\<forall>u\<in>{0<..T}. P (?w u) \<or> Q (?w u))"
    using total ending together by blast
qed

lemma wall_reaches_in_mono:
  assumes "wall_reaches_in P R S" and "\<And>z. P z \<Longrightarrow> Q z"
  shows "wall_reaches_in Q R S"
  using assms unfolding wall_reaches_in_def by blast

end

abbreviation wall_boxes_at where
  "wall_boxes_at Ws x y \<equiv> \<exists>W\<in>set Ws. wall_box_at W x y"

lemma wall_uniform_cell_in:
  assumes p: "0 < p" and mu: "m \<le> p^2" "p^2 \<le> n"
    and ok: "wall_uniform_cell_ok A B m n W"
  shows "model.wall_reaches_in (smul p A) B
      (\<lambda>z. wall_box_at W (p * fst z) (snd z)) (wall_physical_rung p (wc_entry W))
      (wall_physical_rung p (wc_exit W))"
proof -
  interpret field: model "smul p A" B 0 .
  from wall_uniform_cell_path[OF assms] show ?thesis
    unfolding field.wall_reaches_in_def Let_def by blast
qed

lemma wall_uniform_boxes_sound:
  assumes p: "0 < p" and mu: "m \<le> p^2" "p^2 \<le> n"
    and checks: "wall_uniform_cells_ok A B m n R Ws S"
  shows "model.wall_reaches_in (smul p A) B (\<lambda>z. wall_boxes_at Ws (p * fst z) (snd z))
    (wall_physical_rung p R) (wall_physical_rung p S)"
  using checks
proof (induction Ws arbitrary: R)
  case Nil
  then show ?case by (auto intro: model.wall_reaches_in_link wall_physical_subset[OF p])
next
  case (Cons W Ws)
  from Cons.prems have link: "rung_subset R (wc_entry W)" and cell: "wall_uniform_cell_ok A B m n W"
    and rest: "wall_uniform_cells_ok A B m n (wc_exit W) Ws S" by simp_all
  note entry = model.wall_reaches_in_link[where P="\<lambda>z. False", OF wall_physical_subset[OF p link]]
  note cell = wall_uniform_cell_in[OF p mu cell]
  note tail = Cons.IH[OF rest]
  show ?case
    by (rule model.wall_reaches_in_mono[OF model.wall_reaches_in_trans[OF entry
          model.wall_reaches_in_trans[OF cell tail]]]) auto
qed

lemma wall_uniform_cells_append:
  assumes "wall_uniform_cells_ok A B m n R Vs S" "wall_uniform_cells_ok A B m n S Ws U"
  shows "wall_uniform_cells_ok A B m n R (Vs @ Ws) U"
  using assms
proof (induction Vs arbitrary: R)
  case Nil
  then show ?case by (cases Ws) (auto simp: rung_subset_def split: prod.splits)
next
  case (Cons V Vs) then show ?case by simp
qed

lemma wall_boxes_common:
  assumes ordered: "sorted_wrt (\<lambda>V W. wc_start V + wc_step V \<le> wc_start W) Ws"
    and x: "wall_boxes_at Ws x y" and u: "wall_boxes_at Ws u y"
  shows "\<exists>W\<in>set Ws. wall_box_at W x y \<and> wall_box_at W u y"
  using ordered x u
proof (induction Ws)
  case Nil then show ?case by simp
next
  case (Cons V Ws)
  have after: "\<And>W. W \<in> set Ws \<Longrightarrow> wc_start V + wc_step V \<le> wc_start W"
    using Cons.prems(1) by simp
  have separate: "wall_box_at V v y \<Longrightarrow> \<not> wall_boxes_at Ws w y" for v w
  proof
    assume "wall_box_at V v y" "wall_boxes_at Ws w y"
    then obtain W where W: "W \<in> set Ws" "wc_start W < y" "y \<le> wc_start V + wc_step V"
      unfolding wall_box_at_def by blast
    from after[OF W(1)] W(2,3) show False by linarith
  qed
  from Cons.prems show ?case
    using separate[of x u] separate[of u x] Cons.IH by auto
qed

section \<open>Bounds for the scalar graph equation\<close>

definition wall_horiz_box where
  "wall_horiz_box A B X Y = iv 2 * (wall_ivp B Y - X * wall_ivp A Y)"

definition wall_ratio_box_ok where
  "wall_ratio_box_ok A B s K M W =
    (let X = box_iv (wc_box W); Y = box_iv (wc_start W, wc_start W + wc_step W);
         F = wall_horiz_box A B X Y; G = wall_speed_box A B X Y;
         Fx = iv (-2) * wall_ivp A Y;
         Gx = iv 2 * (wall_ivp (pder B) Y - X * wall_ivp (pder A) Y)
     in 0 < lower G \<and> 0 < lower (iv s * F) \<and> upper (iv s * F) \<le> M * lower G \<and>
        upper (Fx * G - F * Gx) \<le> K * (lower G)^2)"

definition wall_ratio_launch_ok where
  "wall_ratio_launch_ok A B s M W =
    (let X = box_iv (wl_x W); Y = box_iv (wl_y W); R = box_iv (0,wl_reach W);
         V = box_iv (wl_slopes W);
         F = wall_launch_a A B X Y R V; G = wall_launch_b A B X Y R V
     in wall_contracting_launch_ok A B W \<and> 0 < lower G \<and>
        0 < lower (iv s * F) \<and> upper (iv s * F) \<le> M * lower G)"

lemma wall_interval_ratio:
  assumes F: "f \<in> set_of (iv s * F)" and G: "g \<in> set_of G"
    and checks: "0 < lower G" "0 < lower (iv s * F)" "upper (iv s * F) \<le> M * lower G"
    and M: "0 \<le> M"
  shows "0 < g" "0 < f/g" "f/g \<le> M"
proof -
  from G checks(1) show g: "0 < g" by (auto simp: set_of_eq)
  from F checks(2) g show "0 < f/g" by (auto simp: set_of_eq)
  have "f \<le> upper (iv s * F)" using F by (simp add: set_of_eq)
  also have "\<dots> \<le> M * lower G" by (rule checks)
  also have "\<dots> \<le> M * g" by (rule mult_left_mono[OF _ M]) (use G in \<open>simp add: set_of_eq\<close>)
  finally show "f/g \<le> M" using g by (simp add: divide_le_eq)
qed

context model
begin

lemma wall_ratio_box_sound:
  assumes ok: "wall_ratio_box_ok pA pB s K M W" and box: "wall_box_at W x y"
    and K: "0 \<le> K" and M: "0 \<le> M"
  shows "0 < Fb x y" "0 < s * (Fa x y / Fb x y)" "s * (Fa x y / Fb x y) \<le> M"
    "\<exists>D. ((\<lambda>v. Fa v y / Fb v y) has_real_derivative D) (at x) \<and> D \<le> K"
proof -
  let ?X = "box_iv (wc_box W)"
  let ?Y = "box_iv (wc_start W, wc_start W + wc_step W)"
  let ?F = "wall_horiz_box pA pB ?X ?Y"
  let ?G = "wall_speed_box pA pB ?X ?Y"
  let ?Fx = "iv (-2) * wall_ivp pA ?Y"
  let ?Gx = "iv 2 * (wall_ivp (pder pB) ?Y - ?X * wall_ivp (pder pA) ?Y)"
  let ?gx = "2 * pev (pder pB) y - 2 * x * pev (pder pA) y"
  let ?N = "(-2 * pev pA y) * Fb x y - Fa x y * ?gx"
  from box have X: "x \<in> set_of ?X" and Y: "y \<in> set_of ?Y"
    by (auto simp: wall_box_at_def box_iv_sound)
  have F: "Fa x y \<in> set_of ?F"
  proof -
    have "2 * (pev pB y - x * pev pA y) \<in> set_of ?F" unfolding wall_horiz_box_def
      by (intro times_in_intervalI minus_in_intervalI in_interval_to_interval X iv_poly_sound[OF Y])
    then show ?thesis by (simp add: Fa_def algebra_simps)
  qed
  have G: "Fb x y \<in> set_of ?G" by (rule wall_speed_sound[OF X Y])
  from ok have C: "0 < lower ?G" "0 < lower (iv s * ?F)" "upper (iv s * ?F) \<le> M * lower ?G"
    "upper (?Fx * ?G - ?F * ?Gx) \<le> K * (lower ?G)^2"
    by (simp_all add: wall_ratio_box_ok_def Let_def)
  note ratio = wall_interval_ratio[OF times_in_intervalI[OF in_interval_to_interval F] G C(1-3) M]
  show g: "0 < Fb x y" by (rule ratio(1))
  show "0 < s * (Fa x y / Fb x y)" "s * (Fa x y / Fb x y) \<le> M" using ratio(2,3) by simp_all
  have Fx: "-2 * pev pA y \<in> set_of ?Fx"
    by (intro times_in_intervalI in_interval_to_interval iv_poly_sound[OF Y])
  have Gx: "?gx \<in> set_of ?Gx"
  proof -
    have "2 * (pev (pder pB) y - x * pev (pder pA) y) \<in> set_of ?Gx"
      by (intro times_in_intervalI minus_in_intervalI in_interval_to_interval X iv_poly_sound[OF Y])
    then show ?thesis by (simp add: algebra_simps)
  qed
  note N = minus_in_intervalI[OF times_in_intervalI[OF Fx G] times_in_intervalI[OF F Gx]]
  have "?N \<le> upper (?Fx * ?G - ?F * ?Gx)" using N by (simp add: set_of_eq)
  also have "\<dots> \<le> K * (lower ?G)^2" by (rule C)
  also have "\<dots> \<le> K * (Fb x y)^2"
    by (intro mult_left_mono[OF _ K] power_mono) (use G C in \<open>auto simp: set_of_eq\<close>)
  finally have "?N / (Fb x y)^2 \<le> K" using g by (simp add: divide_le_eq)
  with wall_ratio_derivative[OF less_imp_neq[OF g, symmetric]] show
    "\<exists>D. ((\<lambda>v. Fa v y / Fb v y) has_real_derivative D) (at x) \<and> D \<le> K" by blast
qed

lemma wall_ratio_launch_sound:
  assumes ok: "wall_ratio_launch_ok pA pB s M W"
    and X: "x \<in> set_of (box_iv (wl_x W))" and Y: "y \<in> set_of (box_iv (wl_y W))"
    and stat: "gradient_flow_field (x,y) = 0"
    and t: "0 < t" "t \<le> wl_reach W"
    and v: "fst (wl_slopes W) \<le> v" "v \<le> snd (wl_slopes W)" and M: "0 \<le> M"
  shows "0 < s * (Fa (x + t * v) (y+t) / Fb (x + t * v) (y+t))"
    "s * (Fa (x + t * v) (y+t) / Fb (x + t * v) (y+t)) \<le> M"
    "\<exists>D. ((\<lambda>u. Fa u (y+t) / Fb u (y+t)) has_real_derivative D) (at (x + t * v)) \<and> D \<le> 0"
proof -
  let ?F = "wall_launch_a pA pB (box_iv (wl_x W)) (box_iv (wl_y W))
    (box_iv (0,wl_reach W)) (box_iv (wl_slopes W))"
  let ?G = "wall_launch_b pA pB (box_iv (wl_x W)) (box_iv (wl_y W))
    (box_iv (0,wl_reach W)) (box_iv (wl_slopes W))"
  from ok have C: "wall_contracting_launch_ok pA pB W"
    "0 < lower ?G" "0 < lower (iv s * ?F)" "upper (iv s * ?F) \<le> M * lower ?G"
    by (simp_all add: wall_ratio_launch_ok_def Let_def)
  have R: "t \<in> set_of (box_iv (0,wl_reach W))" by (rule box_iv_sound) (use t in auto)
  have S: "Fa x y = 0" "Fb x y = 0" using stat by (simp_all add: gradient_flow_field_def zero_prod_def)
  note field = wall_launch_field[OF X Y R box_iv_sound[OF v] t(1) S]
  note ratio = wall_interval_ratio[OF times_in_intervalI[OF in_interval_to_interval field(1)] field(2) C(2-4) M]
  from ratio(2,3) t show "0 < s * (Fa (x + t * v) (y+t) / Fb (x + t * v) (y+t))"
    "s * (Fa (x + t * v) (y+t) / Fb (x + t * v) (y+t)) \<le> M" by simp_all
  show "\<exists>D. ((\<lambda>u. Fa u (y+t) / Fb u (y+t)) has_real_derivative D) (at (x + t * v)) \<and> D \<le> 0"
    by (rule wall_contracting_launch_sound[OF C(1) X Y stat t v])
qed

end

section \<open>Normalized shooting graphs\<close>

context model
begin

lemma wall_flow_graph:
  assumes dom: "{..T} \<subseteq> gradient.existence_ivl 0 z"
    and T: "0 \<le> T"
    and speed: "\<And>t. t \<le> T \<Longrightarrow> 0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))"
    and above: "\<And>t. t \<le> 0 \<Longrightarrow> y < snd (gradient.flow 0 z t)"
    and lim: "(gradient.flow 0 z \<longlongrightarrow> (x,y)) at_bot"
  obtains U J where "U y = x" "continuous_on {y..snd (gradient.flow 0 z T)} U"
    "\<And>b. b \<in> {y<..snd (gradient.flow 0 z T)} \<Longrightarrow>
      J b \<le> T \<and> gradient.flow 0 z (J b) = (U b,b)"
    "J (snd (gradient.flow 0 z T)) = T"
    "y < snd (gradient.flow 0 z T)"
    "strict_mono_on {..T} (\<lambda>t. snd (gradient.flow 0 z t))"
    "\<And>b. b \<in> {y<..snd (gradient.flow 0 z T)} \<Longrightarrow>
      (U has_real_derivative Fa (U b) b / Fb (U b) b) (at b)"
proof -
  let ?f = "gradient.flow 0 z"
  let ?X = "\<lambda>t. fst (?f t)"
  let ?Y = "\<lambda>t. snd (?f t)"
  let ?G = "\<lambda>t. Fb (?X t) (?Y t)"
  let ?E = "gradient.existence_ivl 0 z"
  have der: "(?X has_real_derivative Fa (?X t) (?Y t)) (at t)"
    "(?Y has_real_derivative ?G t) (at t)" if "t \<in> ?E" for t
    using gradient_flow_orbit[of "{t}" 0 z] that by (auto simp: orbit_on_def Fa_def Fb_def)
  have tE: "T \<in> ?E" using dom by auto
  have CX: "isCont ?X T" and CY: "isCont ?Y T" using der[OF tE] DERIV_isCont by blast+
  have cp: "isCont (\<lambda>t. pev P (?Y t)) T" for P by (rule isCont_o2[OF CY pev_cont])
  have co: "isCont ?G T" unfolding Fb_def
    by (intro continuous_intros CX cp gradient.flow_continuous[OF tE])
  have limG: "(?G \<longlongrightarrow> ?G T) (nhds T)"
    by (rule tendsto_at_iff_tendsto_nhds[of "?G" T, THEN iffD1, OF isContD[OF co]])
  have pos: "eventually (\<lambda>t. 0 < ?G t) (nhds T)"
    using order_tendstoD(1)[OF limG, of 0] speed[OF order_refl] by simp
  have ev: "eventually (\<lambda>t. t \<in> ?E) (nhds T)"
    by (rule eventually_nhds_in_open[OF gradient.open_existence_ivl tE])
  from eventually_conj[OF ev pos] obtain eps where eps: "0 < eps"
    "\<And>t. dist t T < eps \<Longrightarrow> t \<in> ?E \<and> 0 < ?G t"
    unfolding eventually_nhds_metric by blast
  let ?H = "T + eps/2"
  have H: "T < ?H" using eps(1) by simp
  have extended_pair: "t \<in> ?E \<and> 0 < ?G t" if "t \<le> ?H" for t
  proof (cases "t \<le> T")
    case True then show ?thesis using dom speed by auto
  next
    case False
    with eps(1) that have "dist t T < eps" by (simp add: dist_real_def abs_of_nonneg)
    then show ?thesis by (rule eps(2))
  qed
  have extended: "t \<in> ?E" "0 < ?G t" if "t \<le> ?H" for t using extended_pair[OF that] by blast+
  have mono: "strict_mono_on {..?H} ?Y"
    by (rule wall_increasing_coordinate[OF der(2)[OF extended(1)] extended(2)])
  have above': "y < ?Y t" if "t \<le> ?H" for t
  proof (cases "t \<le> 0")
    case True then show ?thesis by (rule above)
  next
    case False
    with that H T have "?Y 0 < ?Y t" by (intro strict_mono_onD[OF mono]) auto
    with above[OF order_refl] show ?thesis by linarith
  qed
  have ends: "(?X \<longlongrightarrow> x) at_bot" "(?Y \<longlongrightarrow> y) at_bot"
    using tendsto_fst[OF lim] tendsto_snd[OF lim] by simp_all
  obtain U J where U: "U y = x" "continuous_on {y..?Y ?H} U"
    and graph: "\<And>b. b \<in> {y<..?Y ?H} \<Longrightarrow> J b \<le> ?H \<and> ?Y (J b) = b \<and> ?X (J b) = U b"
    and D: "\<And>b. b \<in> {y<..<?Y ?H} \<Longrightarrow>
      (U has_real_derivative Fa (?X (J b)) (?Y (J b)) / ?G (J b)) (at b)"
    using wall_monotone_graph[OF der(1)[OF extended(1)] der(2)[OF extended(1)] extended(2) above' ends] by blast
  have larger: "?Y T < ?Y ?H" using H by (intro strict_mono_onD[OF mono]) auto
  have end': "y < ?Y T" by (rule above') (use H in simp)
  have actual: "J b \<le> T" "?f (J b) = (U b,b)" if b: "b \<in> {y<..?Y T}" for b
  proof -
    have "b \<in> {y<..?Y ?H}" using b larger by auto
    note g = graph[OF this]
    show "J b \<le> T"
    proof (rule ccontr)
      assume "\<not> J b \<le> T"
      then have "?Y T < ?Y (J b)" using H g by (intro strict_mono_onD[OF mono]) auto
      with b g show False by auto
    qed
    from g show "?f (J b) = (U b,b)" by (metis prod.collapse)
  qed
  have end_time: "J (?Y T) = T"
  proof -
    have b: "?Y T \<in> {y<..?Y T}" using end' by simp
    note g = actual[OF b]
    have "inj_on ?Y {..?H}" by (rule strict_mono_on_imp_inj_on[OF mono])
    from inj_onD[OF this, of "J (?Y T)" T] H g show ?thesis by auto
  qed
  have cont: "continuous_on {y..?Y T} U" by (rule continuous_on_subset[OF U(2)]) (use larger in auto)
  have derivative: "(U has_real_derivative Fa (U b) b / Fb (U b) b) (at b)"
    if b: "b \<in> {y<..?Y T}" for b
  proof -
    have "b \<in> {y<..<?Y ?H}" using b larger by auto
    from D[OF this] actual(2)[OF b] show ?thesis by simp
  qed
  have monoT: "strict_mono_on {..T} ?Y"
  proof (rule strict_mono_onI)
    fix a b assume "a \<in> {..T}" "b \<in> {..T}" "a < b"
    with H show "?Y a < ?Y b" by (intro strict_mono_onD[OF mono]) auto
  qed
  have point: "J b \<le> T \<and> ?f (J b) = (U b,b)" if "b \<in> {y<..?Y T}" for b
    using actual[OF that] by blast
  show thesis by (rule that[OF U(1) cont point end_time end' monoT derivative])
qed

end

lemma wall_physical_rung_section [simp]:
  "fst (wall_physical_rung p S) = fst S"
  by (cases S) (auto split: prod.splits)

definition wall_saddle_at where
  "wall_saddle_at A B W x y \<longleftrightarrow>
    fst (wl_y W) < y \<and> y < snd (wl_y W) \<and>
    fst (wl_x W) \<le> x \<and> x \<le> snd (wl_x W) \<and> model.gradient_flow_field A B (x,y) = 0"

definition wall_graph_tube where
  "wall_graph_tube W Ws x y u b \<longleftrightarrow>
    (if b \<le> fst (wl_rung W) then
      x + (b-y) * fst (wl_slopes W) \<le> u \<and> u \<le> x + (b-y) * snd (wl_slopes W)
    else wall_boxes_at Ws u b)"

definition wall_certified_graph where
  "wall_certified_graph A B W Ws S p x y q U \<longleftrightarrow>
    model.wall_shot_at (smul p A) B (wall_physical_launch p W) (wall_physical_rung p S) q \<and>
    y < fst S \<and> U y = x \<and> U (fst S) = p * fst q \<and> continuous_on {y..fst S} U \<and>
    (\<forall>b\<in>{y<..fst S}.
      (U has_real_derivative p^2 * (wall_F A B (U b) b / wall_G A B (U b) b)) (at b) \<and>
      wall_graph_tube W Ws x y (U b) b \<and> 0 < wall_G A B (U b) b)"

lemma wall_certified_graph_exists:
  assumes p: "0 < p" and mu: "m \<le> p^2" "p^2 \<le> n"
    and launch: "wall_uniform_launch_ok A B m n W"
    and reaches: "model.wall_reaches_in (smul p A) B (\<lambda>z. wall_boxes_at Ws (p * fst z) (snd z))
       (wall_physical_rung p (wl_rung W)) (wall_physical_rung p S)"
    and boxes: "\<And>V x y. V \<in> set Ws \<Longrightarrow> wall_box_at V x y \<Longrightarrow> 0 < wall_G A B x y"
  obtains x y q U where "wall_saddle_at A B W x y" "wall_certified_graph A B W Ws S p x y q U"
proof -
  interpret field: model "smul p A" B 0 .
  interpret base: model A B 0 .
  from wall_uniform_launch_sound[OF p mu launch] obtain x y z where
    s: "fst (wl_y W) < y" "y < snd (wl_y W)" "field.hessian_det x y < 0"
      "field.gradient_flow_field (x,y) = 0"
      "fst (wl_x W)/p \<le> x" "x \<le> snd (wl_x W)/p"
    and z: "wall_rung (wall_physical_rung p (wl_rung W)) z" "{..0} \<subseteq> field.gradient.existence_ivl 0 z"
      "(field.gradient.flow 0 z \<longlongrightarrow> (x,y)) at_bot" "snd z = fst (wl_rung W)"
      "field.wall_past_cone y x (fst (wl_rung W)) (fst (wl_slopes W)/p) (snd (wl_slopes W)/p) z"
    unfolding field.wall_launch_at_def by auto
  have stat: "base.gradient_flow_field (p*x,y) = 0"
    using s(4) wall_scale_field[OF p, of A B "p*x" y] p
    by (auto simp: base.gradient_flow_field_def field.gradient_flow_field_def zero_prod_def)
  have saddle: "wall_saddle_at A B W (p*x) y" using stat s p
    by (auto simp: wall_saddle_at_def divide_le_eq le_divide_eq mult.commute)
  let ?f = "field.gradient.flow 0 z"
  from reaches z(1) obtain T where T: "0 \<le> T" "T \<in> field.gradient.existence_ivl 0 z"
    "wall_rung (wall_physical_rung p S) (?f T)"
    and tube: "\<And>t. t \<in> {0<..T} \<Longrightarrow> wall_boxes_at Ws (p * fst (?f t)) (snd (?f t))"
    unfolding field.wall_reaches_in_def by blast
  from T(3) have "snd (?f T) = fst (wall_physical_rung p S)"
    by (cases "wall_physical_rung p S") (auto simp: wall_rung_def rung_contains_def)
  then have sect: "snd (?f T) = fst S" by simp
  have forward: "{0..T} \<subseteq> field.gradient.existence_ivl 0 z"
    using field.gradient.closed_segment_subset_existence_ivl[OF T(2)] T(1)
    by (simp add: closed_segment_eq_real_ivl)
  have dom: "{..T} \<subseteq> field.gradient.existence_ivl 0 z"
  proof
    fix t assume "t \<in> {..T}"
    then have "t \<in> {..0} \<or> t \<in> {0..T}" by auto
    with z(2) forward show "t \<in> field.gradient.existence_ivl 0 z" by blast
  qed
  have speed: "0 < field.Fb (fst (?f t)) (snd (?f t))" if t: "t \<le> T" for t
  proof (cases "t \<le> 0")
    case True then show ?thesis using z(5) unfolding field.wall_past_cone_def Let_def by blast
  next
    case False
    then have "t \<in> {0<..T}" using t by simp
    from tube[OF this] boxes have "0 < base.Fb (p * fst (?f t)) (snd (?f t))" by blast
    with wall_scale_field(2)[OF p, of A B "p * fst (?f t)" "snd (?f t)"] p show ?thesis by simp
  qed
  have above: "y < snd (?f t)" if "t \<le> 0" for t
    using z(5) that unfolding field.wall_past_cone_def Let_def by blast
  obtain V J where V: "V y = x" "continuous_on {y..fst S} V"
    and J: "\<And>b. b \<in> {y<..fst S} \<Longrightarrow> J b \<le> T \<and> ?f (J b) = (V b,b)"
    and end': "J (fst S) = T" "y < fst S" "strict_mono_on {..T} (\<lambda>t. snd (?f t))"
    and derivative: "\<And>b. b \<in> {y<..fst S} \<Longrightarrow>
      (V has_real_derivative field.Fa (V b) b / field.Fb (V b) b) (at b)"
    using field.wall_flow_graph[OF dom T(1) speed above z(3)] unfolding sect by blast
  let ?U = "\<lambda>b. p * V b"
  have shot: "field.wall_shot_at (wall_physical_launch p W) (wall_physical_rung p S) (?f T)"
    unfolding field.wall_shot_at_def
    by (intro exI[of _ x] exI[of _ y] exI[of _ z] exI[of _ T])
       (use s z T dom speed in auto)
  have at_end: "?U (fst S) = p * fst (?f T)" using J[of "fst S"] end' by auto
  have cont: "continuous_on {y..fst S} ?U" by (intro continuous_intros V)
  have graph_der: "(?U has_real_derivative p^2 * (base.Fa (?U b) b / base.Fb (?U b) b)) (at b)"
    if "b \<in> {y<..fst S}" for b
  proof -
    have d: "(?U has_real_derivative p * (field.Fa (V b) b / field.Fb (V b) b)) (at b)"
      by (rule DERIV_cmult[OF derivative[OF that]])
    have f: "field.Fa (V b) b = base.Fa (?U b) b"
      and g: "field.Fb (V b) b = base.Fb (?U b) b/p"
      using wall_scale_field[OF p, of A B "?U b" b] p by simp_all
    from d p show ?thesis by (simp add: f g power2_eq_square mult_ac)
  qed
  have region: "wall_graph_tube W Ws (p*x) y (?U b) b" if b: "b \<in> {y<..fst S}" for b
  proof (cases "b \<le> fst (wl_rung W)")
    case True
    have j: "J b \<le> 0"
    proof (rule ccontr)
      assume "\<not> J b \<le> 0"
      then have "snd (?f 0) < snd (?f (J b))" using J[OF b] T(1)
        by (intro strict_mono_onD[OF end'(3)]) auto
      with True z(4) J[OF b] show False by auto
    qed
    have cone: "x + (b-y) * (fst (wl_slopes W)/p) \<le> V b"
      "V b \<le> x + (b-y) * (snd (wl_slopes W)/p)"
      using z(5) j J[OF b] unfolding field.wall_past_cone_def Let_def by fastforce+
    from mult_left_mono[OF cone(1) less_imp_le[OF p]] mult_left_mono[OF cone(2) less_imp_le[OF p]]
      True p show ?thesis by (simp add: wall_graph_tube_def distrib_left mult_ac)
  next
    case False
    have "0 < J b" using False J[OF b] z(5)
      unfolding field.wall_past_cone_def Let_def by (cases "J b \<le> 0") auto
    with J[OF b] have "J b \<in> {0<..T}" by auto
    from tube[OF this] J[OF b] False show ?thesis by (simp add: wall_graph_tube_def)
  qed
  have init: "?U y = p*x" using V(1) by simp
  have chart_speed: "0 < base.Fb (?U b) b" if "b \<in> {y<..fst S}" for b
  proof -
    from J[OF that] speed[of "J b"] have "0 < field.Fb (V b) b" by simp
    with wall_scale_field(2)[OF p, of A B "?U b" b] p show ?thesis by (simp add: zero_less_divide_iff)
  qed
  have graph: "wall_certified_graph A B W Ws S p (p*x) y (?f T) ?U"
    unfolding wall_certified_graph_def
    by (intro conjI shot end'(2) init at_end cont ballI graph_der region chart_speed)
  from saddle graph show thesis by (rule that)
qed

section \<open>Continuity and parameter order\<close>

lemma wall_strict_order_from_one_sided_bound:
  fixes w :: "real \<Rightarrow> real"
  assumes T: "0 < T" and c: "continuous_on {0..T} w"
    and base: "w 0 = 0"
    and der: "\<And>t. t \<in> {0<..T} \<Longrightarrow> w t \<le> 0 \<Longrightarrow>
      \<exists>D>K*w t. (w has_real_derivative D) (at t)"
  shows "0 < w T"
proof (rule ccontr)
  assume "\<not> 0 < w T"
  then have end_nonpos: "w T \<le> 0" by simp
  let ?v = "\<lambda>t. exp (-K*t) * w t"
  have c': "continuous_on {0..T} ?v" by (intro continuous_intros c)
  have nonempty: "{0..T} \<noteq> {}" using T by auto
  from continuous_attains_inf[OF compact_Icc nonempty c'] obtain t where
    t: "t \<in> {0..T}" and min: "\<And>s. s \<in> {0..T} \<Longrightarrow> ?v t \<le> ?v s" by blast
  have end': "?v T \<le> 0" using end_nonpos by (simp add: mult_le_0_iff)
  let ?a = "if t = 0 then T else t"
  have a: "?a \<in> {0<..T}" using t T by auto
  have amin: "?v ?a \<le> ?v s" if "s \<in> {0..T}" for s
    using min[OF that] base end' by auto
  have "T \<in> {0..T}" using T by simp
  from order_trans[OF amin[OF this] end'] have "w ?a \<le> 0"
    by (simp add: mult_le_0_iff)
  from der[OF a this] obtain D where D: "K * w ?a < D"
    "(w has_real_derivative D) (at ?a)" by blast
  have e: "((\<lambda>t. exp (-K*t)) has_real_derivative exp (-K*?a) * (-K)) (at ?a)"
    by (auto intro!: derivative_eq_intros)
  have d: "(?v has_real_derivative exp (-K*?a) * (D - K*w ?a)) (at ?a)"
    using DERIV_mult[OF e D(2)] by (simp add: algebra_simps)
  have "0 < exp (-K*?a) * (D - K*w ?a)" using D(1) by simp
  from DERIV_pos_inc_left[OF d this] obtain delta where delta: "0 < delta" and
    inc: "\<And>h. 0 < h \<Longrightarrow> h < delta \<Longrightarrow> ?v (?a - h) < ?v ?a" by blast
  let ?h = "min ?a delta / 2"
  have H: "0 < ?h" "?h < delta" "?a - ?h \<in> {0..T}" using a delta by (auto simp: min_def)
  from inc[OF H(1,2)] amin[OF H(3)] show False by simp
qed

lemma wall_shot_order_from_secant:
  fixes f g :: "real \<Rightarrow> real"
  assumes T: "0 < T" and mn: "m < n"
    and c: "continuous_on {0..T} f" "continuous_on {0..T} g"
    and base: "f 0 = g 0"
    and ode: "\<And>t. t \<in> {0<..T} \<Longrightarrow>
      (f has_real_derivative m * R t (f t)) (at t)"
      "\<And>t. t \<in> {0<..T} \<Longrightarrow>
      (g has_real_derivative n * R t (g t)) (at t)"
    and positive: "\<And>t. t \<in> {0<..T} \<Longrightarrow> 0 < R t (g t)"
    and secant: "\<And>t. t \<in> {0<..T} \<Longrightarrow>
      (g t - f t) * (m * R t (g t) - m * R t (f t)) \<le> K * (g t - f t)^2"
  shows "f T < g T"
proof -
  let ?w = "\<lambda>t. g t - f t"
  have cw: "continuous_on {0..T} ?w" by (intro continuous_intros c)
  have init: "?w 0 = 0" using base by simp
  have "\<exists>D>K * ?w t. (?w has_real_derivative D) (at t)"
    if t: "t \<in> {0<..T}" and w: "?w t \<le> 0" for t
  proof -
    let ?D = "n * R t (g t) - m * R t (f t)"
    let ?d = "m * R t (g t) - m * R t (f t)"
    have d: "K * ?w t \<le> ?d"
    proof (cases "?w t = 0")
      case True then show ?thesis by simp
    next
      case False
      then have wn: "?w t < 0" using w by simp
      from secant[OF t] have "?w t * ?d \<le> ?w t * (K * ?w t)"
        by (simp add: power2_eq_square mult.assoc mult.left_commute)
      with wn show ?thesis by (simp add: mult_le_cancel_left)
    qed
    have eq: "?D = ?d + (n-m) * R t (g t)" by (simp add: algebra_simps)
    have "0 < (n-m) * R t (g t)" using mn positive[OF t] by simp
    with d eq have "K * ?w t < ?D" by linarith
    from this DERIV_diff[OF ode(2)[OF t] ode(1)[OF t]] show ?thesis by blast
  qed
  from wall_strict_order_from_one_sided_bound[OF T cw init this] show ?thesis by simp
qed

lemma wall_tube_between:
  assumes order: "sorted_wrt (\<lambda>V W. wc_start V + wc_step V \<le> wc_start W) Ws"
    and tube: "wall_graph_tube W Ws x y u b" "wall_graph_tube W Ws x y v b"
    and q: "q \<in> {min u v..max u v}"
  shows "wall_graph_tube W Ws x y q b"
proof (cases "b \<le> fst (wl_rung W)")
  case True then show ?thesis using tube q by (auto simp: wall_graph_tube_def)
next
  case False
  from tube False have boxes: "wall_boxes_at Ws u b" "wall_boxes_at Ws v b" by (simp_all add: wall_graph_tube_def)
  from wall_boxes_common[OF order boxes] obtain V where V: "V \<in> set Ws" "wall_box_at V u b" "wall_box_at V v b" by blast
  then have "wall_box_at V q b" using q by (auto simp: wall_box_at_def)
  with V(1) False show ?thesis by (auto simp: wall_graph_tube_def)
qed

context model
begin

lemma wall_tube_ratio:
  assumes K: "0 \<le> K" and M: "0 \<le> M"
    and launch: "wall_ratio_launch_ok pA pB s M W"
    and reach: "fst (wl_rung W) - fst (wl_y W) \<le> wl_reach W"
    and boxes: "\<And>V. V \<in> set Ws \<Longrightarrow> wall_ratio_box_ok pA pB s K M V"
    and saddle: "wall_saddle_at pA pB W x y"
    and b: "y < b" and tube: "wall_graph_tube W Ws x y u b"
  shows "0 < s * (Fa u b / Fb u b)" "s * (Fa u b / Fb u b) \<le> M"
    "\<exists>D. ((\<lambda>v. Fa v b / Fb v b) has_real_derivative D) (at u) \<and> D \<le> K"
proof -
  have all: "0 < s * (Fa u b / Fb u b) \<and> s * (Fa u b / Fb u b) \<le> M \<and>
     (\<exists>D. ((\<lambda>v. Fa v b / Fb v b) has_real_derivative D) (at u) \<and> D \<le> K)"
  proof (cases "b \<le> fst (wl_rung W)")
    case True
    let ?t = "b-y"
    let ?v = "(u-x)/?t"
    from saddle have stat: "gradient_flow_field (x,y) = 0"
      and X: "x \<in> set_of (box_iv (wl_x W))"
      and Y: "y \<in> set_of (box_iv (wl_y W))"
      using box_iv_sound unfolding wall_saddle_at_def by (auto intro: less_imp_le)
    from saddle True reach b have t: "0 < ?t" "?t \<le> wl_reach W"
      unfolding wall_saddle_at_def by auto
    have v: "fst (wl_slopes W) \<le> ?v" "?v \<le> snd (wl_slopes W)"
      using True tube t(1)
      by (auto simp: wall_graph_tube_def le_divide_eq divide_le_eq algebra_simps)
    have sub: "x + ?t * ?v = u" "y + ?t = b" using b by simp_all
    from wall_ratio_launch_sound[OF launch X Y stat t v M] K
    show ?thesis unfolding sub by (meson order_trans)
  next
    case False
    then obtain V where V: "V \<in> set Ws" "wall_box_at V u b" using tube unfolding wall_graph_tube_def by auto
    from wall_ratio_box_sound[OF boxes[OF V(1)] V(2) K M] show ?thesis by blast
  qed
  from all show "0 < s * (Fa u b / Fb u b)" "s * (Fa u b / Fb u b) \<le> M"
    "\<exists>D. ((\<lambda>v. Fa v b / Fb v b) has_real_derivative D) (at u) \<and> D \<le> K" by blast+
qed

lemma wall_saddle_at_unique:
  assumes "wall_unique_critical_ok pA pB (wl_y W)"
    "wall_saddle_at pA pB W x y" "wall_saddle_at pA pB W u v"
  shows "x = u" "y = v"
  using assms wall_unique_critical_sound[OF assms(1)]
  unfolding wall_saddle_at_def by blast+

end

theorem wall_certified_family:
  assumes lr: "l \<le> r" and positive: "\<And>p. p \<in> {l..r} \<Longrightarrow> 0 < p"
    and mu: "\<And>p. p \<in> {l..r} \<Longrightarrow> m \<le> p^2" "\<And>p. p \<in> {l..r} \<Longrightarrow> p^2 \<le> n"
    and sign: "s = 1 \<or> s = -1" and K: "0 \<le> K" and M: "0 \<le> M"
    and launch: "wall_uniform_launch_ok A B m n W"
    and reaches: "\<And>p. p \<in> {l..r} \<Longrightarrow>
       model.wall_reaches_in (smul p A) B (\<lambda>z. wall_boxes_at Ws (p * fst z) (snd z))
         (wall_physical_rung p (wl_rung W)) (wall_physical_rung p S)"
    and order: "sorted_wrt (\<lambda>V W. wc_start V + wc_step V \<le> wc_start W) Ws"
    and boxes: "list_all (wall_ratio_box_ok A B s K M) Ws"
    and cone: "wall_ratio_launch_ok A B s M W" "fst (wl_rung W) - fst (wl_y W) \<le> wl_reach W"
    and unique: "wall_unique_critical_ok A B (wl_y W)"
  shows "\<exists>q. (\<forall>p\<in>{l..r}. model.wall_shot_at (smul p A) B (wall_physical_launch p W)
       (wall_physical_rung p S) (q p)) \<and>
     continuous_on {l..r} (\<lambda>p. p * fst (q p)) \<and> strict_mono_on {l..r} (\<lambda>p. s * (p * fst (q p))) \<and>
     (\<forall>p\<in>{l<..<r}. \<exists>D>0. ((\<lambda>v. s * (v * fst (q v))) has_real_derivative D) (at p))"
proof -
  interpret base: model A B 0 .
  let ?I = "{l..r}"
  have l: "l \<in> ?I" using lr by simp
  have box: "wall_ratio_box_ok A B s K M V" if "V \<in> set Ws" for V
    using boxes that unfolding list_all_iff by blast
  have ex: "\<exists>x y q U. wall_saddle_at A B W x y \<and> wall_certified_graph A B W Ws S p x y q U"
    if "p \<in> ?I" for p
  proof -
    have speed: "0 < base.Fb u b" if "V \<in> set Ws" "wall_box_at V u b" for V u b
      by (rule base.wall_ratio_box_sound(1)[OF box[OF that(1)] that(2) K M])
    show ?thesis
    proof (rule wall_certified_graph_exists[OF positive[OF that] mu(1)[OF that] mu(2)[OF that]
          launch reaches[OF that]])
      show "0 < wall_G A B u b" if "V \<in> set Ws" "wall_box_at V u b" for V u b
        by (rule speed[OF that])
    next
      fix x y q U assume "wall_saddle_at A B W x y" "wall_certified_graph A B W Ws S p x y q U"
      then show ?thesis by (intro exI[of _ x] exI[of _ y] exI[of _ q] exI[of _ U]) simp
    qed
  qed
  from ex[OF l] obtain x y where saddle: "wall_saddle_at A B W x y" by blast
  have ex': "\<exists>q U. wall_certified_graph A B W Ws S p x y q U" if "p \<in> ?I" for p
  proof -
    from ex[OF that] obtain u v q U where
      "wall_saddle_at A B W u v" "wall_certified_graph A B W Ws S p u v q U" by blast
    with base.wall_saddle_at_unique[OF unique saddle this(1)] show ?thesis by blast
  qed
  have "\<forall>p. \<exists>q U. p \<in> ?I \<longrightarrow> wall_certified_graph A B W Ws S p x y q U"
    using ex' by blast
  from choice[OF this] obtain q where
    "\<forall>p. \<exists>U. p \<in> ?I \<longrightarrow> wall_certified_graph A B W Ws S p x y (q p) U" by blast
  from choice[OF this] obtain U where graph: "wall_certified_graph A B W Ws S p x y (q p) (U p)"
    if "p \<in> ?I" for p using that by blast
  let ?T = "fst S-y"
  let ?X = "\<lambda>p t. U p (y+t)"
  let ?R = "\<lambda>t u. base.Fa u (y+t) / base.Fb u (y+t)"
  let ?F = "\<lambda>p t u. p^2 * ?R t u"
  let ?H = "K*r^2"
  have T: "0 < ?T" using graph[OF l] unfolding wall_certified_graph_def by simp
  have H: "0 \<le> ?H" using K by simp
  have shift: "continuous_on {0..?T} (\<lambda>t. y+t)" by (intro continuous_intros)
  have c: "continuous_on {0..?T} (?X p)" if "p \<in> ?I" for p
    by (rule continuous_on_compose2[OF _ shift, where t="{y..fst S}"])
       (use graph[OF that] in \<open>auto simp: wall_certified_graph_def\<close>)
  have initial: "?X p 0 = x" if "p \<in> ?I" for p using graph[OF that] by (simp add: wall_certified_graph_def)
  have ode: "(?X p has_real_derivative ?F p t (?X p t)) (at t)"
    if "p \<in> ?I" and t: "t \<in> {0<..?T}" for p t
  proof -
    have b: "y+t \<in> {y<..fst S}" using t by auto
    have D: "(U p has_real_derivative ?F p t (?X p t)) (at (y+t))"
      using graph[OF that(1)] b unfolding wall_certified_graph_def by blast
    have offset: "((\<lambda>t. y+t) has_real_derivative 1) (at t within UNIV)"
      by (auto intro!: derivative_eq_intros)
    from DERIV_chain2[OF D offset] show ?thesis by simp
  qed
  have tube: "wall_graph_tube W Ws x y (?X p t) (y+t)"
    if "p \<in> ?I" "t \<in> {0<..?T}" for p t
    using graph[OF that(1)] that(2) unfolding wall_certified_graph_def by simp
  have ratio: "0 < s * ?R t v \<and> s * ?R t v \<le> M \<and>
     (\<exists>D. ((?R t) has_real_derivative D) (at v) \<and> D \<le> K)"
    if t: "t \<in> {0<..?T}" and v: "wall_graph_tube W Ws x y v (y+t)" for t v
  proof -
    have "y < y+t" using t by simp
    from base.wall_tube_ratio[OF K M cone box saddle this v] show ?thesis by blast
  qed
  have state: "(?X p t - ?X q t) * (?F p t (?X p t) - ?F p t (?X q t))
      \<le> ?H * (?X p t - ?X q t)^2"
    if p: "p \<in> ?I" and q: "q \<in> ?I" and t: "t \<in> {0<..?T}" for p q t
  proof (rule wall_state_secant)
    fix v assume v: "v \<in> {min (?X p t) (?X q t)..max (?X p t) (?X q t)}"
    from ratio[OF t wall_tube_between[OF order tube[OF p t] tube[OF q t] v]]
    obtain D where D: "((?R t) has_real_derivative D) (at v)" "D \<le> K" by blast
    have "p^2 * D \<le> p^2 * K" by (intro mult_left_mono D zero_le_power2)
    also have "\<dots> \<le> ?H" using p positive[OF p] K
      by (auto simp: mult.commute intro!: mult_left_mono power_mono)
    finally have "p^2 * D \<le> ?H" .
    moreover have "((?F p t) has_real_derivative p^2 * D) (at v)"
      by (rule DERIV_cmult[OF D(1)])
    ultimately show "\<exists>D. ((?F p t) has_real_derivative D) (at v) \<and> D \<le> ?H" by blast
  qed
  have absR: "\<bar>?R t (?X q t)\<bar> \<le> M" if "q \<in> ?I" "t \<in> {0<..?T}" for q t
    using ratio[OF that(2) tube[OF that]] sign by (auto simp: abs_if)
  have param: "\<bar>?F p t (?X q t)-?F q t (?X q t)\<bar> \<le> M * \<bar>p^2-q^2\<bar>"
    if "p \<in> ?I" "q \<in> ?I" "t \<in> {0<..<?T}" for p q t
  proof -
    have t: "t \<in> {0<..?T}" using that by auto
    show ?thesis unfolding left_diff_distrib[symmetric] abs_mult
      using mult_left_mono[OF absR[OF that(2) t] abs_ge_zero, of "p^2-q^2"] by (simp add: mult.commute)
  qed
  have final: "?X p ?T = p * fst (q p)" if "p \<in> ?I" for p
    using graph[OF that] by (simp add: wall_certified_graph_def)
  have cont0: "continuous_on ?I (\<lambda>p. ?X p ?T)"
  proof (rule wall_shot_continuous[where F="?F" and m="\<lambda>p. p^2", OF T H M c initial])
    show "(?X p has_real_derivative ?F p t (?X p t)) (at t)"
      if "p \<in> ?I" "t \<in> {0<..<?T}" for p t
      by (rule ode[OF that(1)]) (use that in auto)
    show "(?X p t - ?X q t) * (?F p t (?X p t) - ?F p t (?X q t)) \<le> ?H * (?X p t - ?X q t)^2"
      if "p \<in> ?I" "q \<in> ?I" "t \<in> {0<..<?T}" for p q t
      by (rule state[OF that(1,2)]) (use that in auto)
    show "\<bar>?F p t (?X q t)-?F q t (?X q t)\<bar> \<le> M * \<bar>p^2-q^2\<bar>"
      if "p \<in> ?I" "q \<in> ?I" "t \<in> {0<..<?T}" for p q t by (rule param[OF that])
    show "continuous_on ?I (\<lambda>p::real. p^2)" by (intro continuous_intros)
  qed
  have cont: "continuous_on ?I (\<lambda>p. p * fst (q p))"
    using continuous_on_cong[where s="?I" and t="?I" and f="\<lambda>p. ?X p ?T"
      and g="\<lambda>p. p * fst (q p)", OF refl final] cont0 by blast
  have ordered: "s * (?X p T') < s * (?X q T')"
    if p': "p \<in> ?I" and q': "q \<in> ?I" and less: "p < q" and T': "T' \<in> {0<..?T}" for p q T'
  proof -
    have squares: "p^2 < q^2" using less positive[OF p'] by (intro power_strict_mono) auto
    let ?G = "\<lambda>t u. s * ?R t u"
    have rhs: "(s * p^2) * ?G t u = ?F p t u" for p t u using sign by (auto simp: mult.assoc)
    have sub: "t \<in> {0<..?T}" if "t \<in> {0<..T'}" for t using T' that by auto
    have T'pos: "0 < T'" using T' by simp
    have c': "continuous_on {0..T'} (?X p)" if "p \<in> ?I" for p
      by (rule continuous_on_subset[OF c[OF that]]) (use T' in auto)
    have od: "(?X p has_real_derivative (s*p^2) * ?G t (?X p t)) (at t)"
      if "p \<in> ?I" "t \<in> {0<..T'}" for p t unfolding rhs by (rule ode[OF that(1) sub[OF that(2)]])
    have pos: "0 < ?G t (?X p t)" if "p \<in> ?I" "t \<in> {0<..T'}" for p t
      using ratio[OF sub[OF that(2)] tube[OF that(1) sub[OF that(2)]]] by blast
    have cmp: "?X p T' < ?X q T'" if p: "p \<in> ?I" and q: "q \<in> ?I" and ord: "s*p^2 < s*q^2" for p q
    proof (rule wall_shot_order_from_secant[OF T'pos ord c'[OF p] c'[OF q] _ od[OF p] od[OF q] pos[OF q], where K="?H"])
      show "?X p 0 = ?X q 0" using initial[OF p] initial[OF q] by simp
      fix t assume t: "t \<in> {0<..T'}"
      have w: "?X q t - ?X p t = -(?X p t - ?X q t)" by simp
      have d: "(s * p^2) * ?G t (?X q t) - (s * p^2) * ?G t (?X p t) =
        -(?F p t (?X p t) - ?F p t (?X q t))" unfolding rhs by simp
      show "(?X q t - ?X p t) * ((s * p^2) * ?G t (?X q t) - (s * p^2) * ?G t (?X p t))
        \<le> ?H * (?X q t - ?X p t)^2"
        using state[OF p q sub[OF t]] by (simp only: w d minus_mult_minus power2_minus)
    qed
    from sign squares cmp[OF p' q'] cmp[OF q' p'] show ?thesis by auto
  qed
  have order': "strict_mono_on ?I (\<lambda>p. s * (p * fst (q p)))"
  proof (rule strict_mono_onI)
    fix p v assume p: "p \<in> ?I" and v: "v \<in> ?I" and less: "p < v"
    have "?T \<in> {0<..?T}" using T by simp
    from ordered[OF p v less this] final[OF p] final[OF v]
    show "s * (p * fst (q p)) < s * (v * fst (q v))" by simp
  qed
  let ?D = "\<lambda>t u. ((-2 * pev A (y+t)) * base.Fb u (y+t) -
      base.Fa u (y+t) * (2 * pev (pder B) (y+t) - 2 * u * pev (pder A) (y+t))) / (base.Fb u (y+t))^2"
  let ?U = "{z. 0 < base.Fb (snd z) (y+fst z)}"
  have poly: "continuous_on J (\<lambda>z::real\<times>real. pev P (y+fst z))" for J P
    by (rule continuous_on_compose2[where t=UNIV])
       (auto intro!: continuous_intros continuous_at_imp_continuous_on pev_cont)
  have fb: "continuous_on J (\<lambda>z. base.Fb (snd z) (y+fst z))" for J
    unfolding base.Fb_def by (intro continuous_intros poly)
  have fa: "continuous_on J (\<lambda>z. base.Fa (snd z) (y+fst z))" for J
    unfolding base.Fa_def by (intro continuous_intros poly)
  have Uopen: "open ?U" by (intro open_Collect_less continuous_intros fb)
  have smooth: "continuous_on ?U (case_prod ?R)" "continuous_on ?U (case_prod ?D)"
    unfolding split_beta'
    by (intro continuous_intros fb fa poly; simp)+
  have der: "((?R t) has_real_derivative ?D t v) (at v)" if "(t,v) \<in> ?U" for t v
    by (rule base.wall_ratio_derivative) (use that in auto)
  have gr: "(t,?X p t) \<in> ?U" if "p \<in> ?I" "t \<in> {0<..?T}" for p t
  proof -
    have b: "y+t \<in> {y<..fst S}" using that by auto
    from graph[OF that(1)] b show ?thesis unfolding wall_certified_graph_def by auto
  qed
  have pos: "0 < s * ?R t (?X p t)" if "p \<in> ?I" "t \<in> {0<..?T}" for p t
    using ratio[OF that(2) tube[OF that]] by blast
  have a: "p^2 * ?D t (?X p t) \<le> ?H" if p: "p \<in> ?I" and t: "t \<in> {0<..?T}" for p t
  proof -
    from ratio[OF t tube[OF p t]] obtain v where v: "((?R t) has_real_derivative v) (at (?X p t))" "v \<le> K" by blast
    from DERIV_unique[OF der[OF gr[OF p t]] v(1)] v(2) have "?D t (?X p t) \<le> K" by simp
    then have "p^2 * ?D t (?X p t) \<le> p^2 * K" by (intro mult_left_mono) auto
    also have "\<dots> \<le> ?H" using p positive[OF p] K
      by (auto simp: mult.commute intro!: mult_left_mono power_mono)
    finally show ?thesis .
  qed
  have derivatives: "\<exists>D>0. ((\<lambda>v. s * (v * fst (q v))) has_real_derivative D) (at p)"
    if p: "p \<in> {l<..<r}" for p
  proof -
    from p positive[OF l] have lp: "0 < l" "l < p" "p < r" and pI: "p \<in> ?I" by auto
    obtain v where v: "0 < v" "((\<lambda>q. s * ?X q ?T) has_real_derivative v) (at p)"
    proof -
      from wall_parameter_derivative[where R="?R" and D="?D" and X="?X",
          OF lp T H M sign c initial _ _ absR Uopen gr[OF pI] smooth der a[OF pI] pos[OF pI]]
      show ?thesis
        using that ode state ordered[OF pI]
        by (fastforce intro: less_imp_le)
    qed
    have ev: "eventually (\<lambda>v. s * (?X v ?T) = s * (v * fst (q v))) (nhds p)"
      if "p \<in> {l<..<r}" for p
    proof -
      have "eventually (\<lambda>v. v \<in> {l<..<r}) (nhds p)"
        by (rule eventually_nhds_in_open[OF open_greaterThanLessThan that])
      then show ?thesis by (rule eventually_mono) (use final in auto)
    qed
    from v ev[OF p] DERIV_cong_ev
    show ?thesis by (metis refl)
  qed
  show ?thesis by (intro exI[of _ q] conjI cont order' ballI derivatives) (use graph in \<open>auto simp: wall_certified_graph_def\<close>)
qed

end
