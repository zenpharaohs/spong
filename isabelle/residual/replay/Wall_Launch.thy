theory Wall_Launch
  imports Wall_Taylor
begin

text \<open>
  Divide the two field components by distance from the saddle before
  interval evaluation. The critical - point equations cancel the constant
  terms. This permits a short straight cone and a very small exit rung.
\<close>

abbreviation wall_ivp where "wall_ivp P Z \<equiv> iv_eval (map iv P) Z"
abbreviation wall_ivs where "wall_ivs P Y R \<equiv> iv_eval (tl (iv_shift Y P)) R"

definition wall_launch_a where
  "wall_launch_a A B X Y R V =
    iv 2 * (wall_ivs B Y R - X * wall_ivs A Y R - V * wall_ivp A (Y + R))"

definition wall_launch_b where
  "wall_launch_b A B X Y R V =
    (X + R * V) * (iv 2 * wall_ivs (pder B) Y R -
      X * wall_ivs (pder A) Y R - V * wall_ivp (pder A) (Y + R)) +
    V * (iv 2 * wall_ivp (pder B) Y - X * wall_ivp (pder A) Y)"

lemma launch_b_factor:
  fixes x y t v c u j k :: real
  assumes "x * (2 * c - x * u) = 0"
  shows "(x + t * v) * (2 * (c + t * j)-(x + t * v)*(u + t * k)) =
    t * ((x + t * v)*(2 * j - x * k - v * (u + t * k))+v * (2 * c - x * u))"
proof -
  have "(x + t * v) * (2 * (c + t * j)-(x + t * v)*(u + t * k)) =
    t * ((x + t * v)*(2 * j - x * k - v * (u + t * k))+v * (2 * c - x * u)) + x * (2 * c - x * u)"
    by (simp add: algebra_simps)
  then show ?thesis using assms by simp
qed

context model
begin

lemma wall_launch_field:
  assumes X: "x \<in> set_of X" and Y: "y \<in> set_of Y"
    and R: "t \<in> set_of R" and V: "v \<in> set_of V"
    and t: "0 < t" and stat: "Fa x y = 0" "Fb x y = 0"
  shows "Fa (x + t * v) (y + t)/t \<in> set_of (wall_launch_a pA pB X Y R V)"
    "Fb (x + t * v) (y + t)/t \<in> set_of (wall_launch_b pA pB X Y R V)"
proof -
  note YR = plus_in_intervalI[OF Y R]
  note P = iv_poly_sound[OF YR, of pA] iv_poly_sound[OF YR, of "pder pA"]
  note Q = iv_poly_sound[OF Y, of "pder pA"] iv_poly_sound[OF Y, of "pder pB"]
  note S = iv_secant_sound[OF Y R, of pA] iv_secant_sound[OF Y R, of pB]
    iv_secant_sound[OF Y R, of "pder pA"] iv_secant_sound[OF Y R, of "pder pB"]
  have nz: "t \<noteq> 0" using t by simp
  have FA: "x * pev pA y = pev pB y" using stat(1) by (simp add: Fa_def)
  have eqA: "pev pA (y + t) = pev pA y + t * secant pA y t"
    and eqB: "pev pB (y + t) = pev pB y + t * secant pB y t"
    by (rule secant_identity)+
  have f: "Fa (x + t * v) (y + t)/t =
    2 * (secant pB y t - x * secant pA y t - v * pev pA (y + t))"
  proof (subst nonzero_divide_eq_eq[OF nz])
    show "Fa (x + t * v) (y + t) =
      2 * (secant pB y t - x * secant pA y t - v * pev pA (y + t)) * t"
      unfolding Fa_def eqA eqB
      by (simp add: algebra_simps flip: FA)
  qed
  have g0: "x * (2 * pev (pder pB) y - x * pev (pder pA) y) = 0"
    using stat(2) by (simp add: Fb_def power2_eq_square algebra_simps)
  have g: "Fb (x + t * v) (y + t)/t =
    (x + t * v)*(2 * secant (pder pB) y t - x * secant (pder pA) y t - v * pev (pder pA) (y + t))
      + v * (2 * pev (pder pB) y - x * pev (pder pA) y)"
  proof (subst nonzero_divide_eq_eq[OF nz])
    let ?j = "secant (pder pB) y t"
    let ?k = "secant (pder pA) y t"
    have form: "Fb (x + t * v) (y + t) =
      (x + t * v) * (2 * pev (pder pB) (y + t) - (x + t * v) * pev (pder pA) (y + t))"
      by (simp add: Fb_def power2_eq_square algebra_simps)
    have A': "pev (pder pA) (y + t) = pev (pder pA) y + t * ?k"
      and B': "pev (pder pB) (y + t) = pev (pder pB) y + t * ?j"
      by (rule secant_identity)+
    show "Fb (x + t * v) (y + t) =
      ((x + t * v) * (2 * ?j - x * ?k - v * pev (pder pA) (y + t))
        + v * (2 * pev (pder pB) y - x * pev (pder pA) y)) * t"
      unfolding form A' B'
      using launch_b_factor[OF g0, of t v ?j ?k] by (simp only: mult.commute[of t])
  qed
  show "Fa (x + t * v) (y + t)/t \<in> set_of (wall_launch_a pA pB X Y R V)"
    unfolding f wall_launch_a_def
    by (intro times_in_intervalI minus_in_intervalI X V P S in_interval_to_interval)
  show "Fb (x + t * v) (y + t)/t \<in> set_of (wall_launch_b pA pB X Y R V)"
    unfolding g wall_launch_b_def
    by (intro plus_in_intervalI times_in_intervalI minus_in_intervalI X R V P Q S in_interval_to_interval)
qed

end

datatype wall_launch = Wall_Launch
  (wl_broot: bool) (wl_up: bool) (wl_x: "real \<times> real") (wl_y: "real \<times> real")
  (wl_reach: real) (wl_slopes: "real \<times> real") (wl_rung: ascent_rung)

definition wall_launch_ok where
  "wall_launch_ok A B W =
    (let X = box_iv (wl_x W); Y = box_iv (wl_y W);
         a = fst (wl_y W); b = snd (wl_y W); V = box_iv (wl_slopes W);
         v0 = fst (wl_slopes W); v1 = snd (wl_slopes W);
         r = fst (wl_rung W); R = box_iv (0,wl_reach W);
         P = (if wl_broot W then B else bn_p A B);
         E = X + (iv r - Y)*V;
         AA = wall_ivp A Y; BB = wall_ivp B Y
     in a < b \<and> fst (wl_x W) \<le> snd (wl_x W) \<and> v0 < v1 \<and>
        b < r \<and> r - a \<le> wl_reach W \<and>
        root_ok 0 P a b (wl_up W) \<and>
        (0 < lower AA \<or> upper AA < 0) \<and>
        upper (AA * wall_ivp (pder (bn_p A B)) Y) < 0 \<and>
        (if wl_broot W then fst (wl_x W) \<le> 0 \<and> 0 \<le> snd (wl_x W)
         else 0 \<le> lower (AA * (BB - iv (fst (wl_x W)) * AA)) \<and>
              0 \<le> lower (AA * (iv (snd (wl_x W)) * AA - BB))) \<and>
        fst (snd (wl_rung W)) \<le> lower E \<and> upper E \<le> snd (snd (wl_rung W)) \<and>
        0 < lower (wall_launch_b A B X Y R V) \<and>
        0 < lower (wall_launch_a A B X Y R (iv v0) - iv v0 * wall_launch_b A B X Y R (iv v0)) \<and>
        upper (wall_launch_a A B X Y R (iv v1) - iv v1 * wall_launch_b A B X Y R (iv v1)) < 0)"

context model
begin

theorem checked_wall_launch:
  assumes ok: "wall_launch_ok pA pB W"
  shows "\<exists>x y z. fst (wl_y W) < y \<and> y < snd (wl_y W) \<and>
    fst (wl_x W) \<le> x \<and> x \<le> snd (wl_x W) \<and>
    hessian_det x y < 0 \<and> gradient_flow_field (x,y) = 0 \<and>
    wall_rung (wl_rung W) z \<and> {..0} \<subseteq> gradient.existence_ivl 0 z \<and>
    (gradient.flow 0 z \<longlongrightarrow> (x,y)) at_bot \<and>
    (\<forall>t\<le>0. y < snd (gradient.flow 0 z t)) \<and>
    wall_past_cone y x (fst (wl_rung W)) (fst (wl_slopes W)) (snd (wl_slopes W)) z"
proof -
  let ?a = "fst (wl_y W)"
  let ?b = "snd (wl_y W)"
  let ?X = "box_iv (wl_x W)"
  let ?Y = "box_iv (wl_y W)"
  let ?V = "box_iv (wl_slopes W)"
  let ?lo = "fst (wl_slopes W)"
  let ?hi = "snd (wl_slopes W)"
  let ?r = "fst (wl_rung W)"
  let ?R = "box_iv (0,wl_reach W)"
  let ?P = "if wl_broot W then pB else bn_p pA pB"
  let ?AA = "wall_ivp pA ?Y"
  let ?BB = "wall_ivp pB ?Y"
  let ?E = "?X + (iv ?r - ?Y) * ?V"
  let ?F = "wall_launch_a pA pB ?X ?Y ?R"
  let ?G = "wall_launch_b pA pB ?X ?Y ?R"
  from ok have root: "root_ok 0 ?P ?a ?b (wl_up W)" "?a < ?b"
    and geo: "?lo < ?hi" "?b < ?r" "?r - ?a \<le> wl_reach W"
    and nozero: "0 < lower ?AA \<or> upper ?AA < 0"
    and det: "upper (?AA * wall_ivp (pder (bn_p pA pB)) ?Y) < 0"
    and xbox: "if wl_broot W then fst (wl_x W) \<le> 0 \<and> 0 \<le> snd (wl_x W)
      else 0 \<le> lower (?AA * (?BB - iv (fst (wl_x W)) * ?AA)) \<and>
      0 \<le> lower (?AA * (iv (snd (wl_x W)) * ?AA - ?BB))"
    and out: "fst (snd (wl_rung W)) \<le> lower ?E" "upper ?E \<le> snd (snd (wl_rung W))"
    and tests: "0 < lower (?G ?V)"
      "0 < lower (?F (iv ?lo) - iv ?lo * ?G (iv ?lo))"
      "upper (?F (iv ?hi) - iv ?hi * ?G (iv ?hi)) < 0"
    by (simp_all add: wall_launch_ok_def Let_def)
  from root_ok_sound[OF root] obtain y where y: "?a < y" "y < ?b" "pev ?P y = 0" by blast
  have Y: "y \<in> set_of ?Y" by (rule box_iv_sound) (use y in auto)
  have bn: "pev (bn_p pA pB) y = 0" using y(3) by (cases "wl_broot W") (simp_all add: bn_p_def)
  note A = iv_poly_sound[OF Y, of pA]
  have nz: "0 \<notin> set_of ?AA" using nozero by (auto simp: set_of_eq)
  have nzA: "pev pA y \<noteq> 0" using A nz by auto
  let ?x = "a_star y"
  have x_bounds: "fst (wl_x W) \<le> ?x \<and> ?x \<le> snd (wl_x W)"
  proof (cases "wl_broot W")
    case True then show ?thesis
      using xbox y(3) by (simp_all add: a_star_def)
  next
    case False
    note B = iv_poly_sound[OF Y, of pB]
    have lower: "pev pA y * (pev pB y - fst (wl_x W) * pev pA y) \<in>
      set_of (?AA * (?BB - iv (fst (wl_x W)) * ?AA))"
      by (intro times_in_intervalI minus_in_intervalI A B in_interval_to_interval)
    have upper: "pev pA y * (snd (wl_x W) * pev pA y - pev pB y) \<in>
      set_of (?AA * (iv (snd (wl_x W)) * ?AA - ?BB))"
      by (intro times_in_intervalI minus_in_intervalI A B in_interval_to_interval)
    have bounds: "0 \<le> pev pA y * (pev pB y - fst (wl_x W) * pev pA y)"
      "0 \<le> pev pA y * (snd (wl_x W) * pev pA y - pev pB y)"
      using lower upper xbox False by (auto simp: set_of_eq intro: order_trans)
    show ?thesis
      using bounds nzA by (auto simp: a_star_def mult_le_0_iff zero_le_mult_iff
        le_divide_eq divide_le_eq diff_ge_0_iff_ge mult.commute)
  qed
  have X: "?x \<in> set_of ?X" by (rule box_iv_sound) (use x_bounds in auto)
  have critical: "Fa ?x y = 0" "Fb ?x y = 0" using critical_iff[OF nzA, of ?x] bn by simp_all
  have stat: "gradient_flow_field (?x,y) = 0" by (simp add: gradient_flow_field_def critical zero_prod_def)
  have product: "pev pA y * pev (pder (bn_p pA pB)) y < 0"
    using times_in_intervalI[OF A iv_poly_sound[OF Y, of "pder (bn_p pA pB)"]]
      det by (auto simp: set_of_eq intro: le_less_trans)
  have neg: "hessian_det ?x y < 0"
    unfolding hessian_det_derivative[OF nzA bn]
    using product by (auto simp: mult_less_0_iff divide_less_0_iff)
  have reach: "y < ?r" using y geo by simp
  have inside: "t \<in> set_of ?R" if "0 < t" "t \<le> ?r - y" for t
    by (rule box_iv_sound) (use y geo that in auto)
  have rate: "lower (?G ?V) * t \<le> Fb (?x + t * v) (y + t)"
    if t: "0 < t" "t \<le> ?r - y" and v: "?lo \<le> v" "v \<le> ?hi" for t v
    using wall_launch_field(2)[OF X Y inside[OF t] box_iv_sound[OF v] t(1) critical] t(1)
    by (simp add: set_of_eq le_divide_eq)
  have side: "(Fa (?x + t * v) (y + t) - v * Fb (?x + t * v) (y + t))/t \<in> set_of (?F (iv v) - iv v * ?G (iv v))"
    if t: "0 < t" "t \<le> ?r - y" for t v
  proof -
    note field = wall_launch_field[OF X Y inside[OF t] in_interval_to_interval t(1) critical, of v]
    from minus_in_intervalI[OF field(1) times_in_intervalI[OF in_interval_to_interval field(2)], of v]
    show ?thesis by (simp add: diff_divide_distrib)
  qed
  have lo: "0 < Fa (?x + t * ?lo) (y + t) - ?lo * Fb (?x + t * ?lo) (y + t)"
    if "0 < t" "t \<le> ?r - y" for t
  proof -
    let ?L = "?F (iv ?lo) - iv ?lo * ?G (iv ?lo)"
    let ?v = "Fa (?x + t * ?lo) (y + t) - ?lo * Fb (?x + t * ?lo) (y + t)"
    have "lower ?L \<le> ?v/t"
      using side[OF that, of ?lo] by (simp only: set_of_eq atLeastAtMost_iff; blast)
    from less_le_trans[OF tests(2) this] that(1) show ?thesis by (simp add: zero_less_divide_iff)
  qed
  have hi: "Fa (?x + t * ?hi) (y + t) - ?hi * Fb (?x + t * ?hi) (y + t) < 0"
    if "0 < t" "t \<le> ?r - y" for t
  proof -
    let ?U = "?F (iv ?hi) - iv ?hi * ?G (iv ?hi)"
    let ?v = "Fa (?x + t * ?hi) (y + t) - ?hi * Fb (?x + t * ?hi) (y + t)"
    have "?v/t \<le> upper ?U"
      using side[OF that, of ?hi] by (simp only: set_of_eq atLeastAtMost_iff; blast)
    from le_less_trans[OF this tests(3)] that(1) show ?thesis by (simp add: divide_less_0_iff)
  qed
  obtain z where z: "snd z = ?r" "?x + (?r - y) * ?lo \<le> fst z" "fst z \<le> ?x + (?r - y) * ?hi"
    "{..0} \<subseteq> gradient.existence_ivl 0 z"
    "(gradient.flow 0 z \<longlongrightarrow> (?x,y)) at_bot"
    "\<forall>t\<le>0. y < snd (gradient.flow 0 z t)"
    "wall_past_cone y ?x ?r ?lo ?hi z"
    using wall_cone_launch[OF stat reach geo(1) tests(1) rate lo hi] by blast
  have v: "?lo \<le> (fst z - ?x)/(?r - y)" "(fst z - ?x)/(?r - y) \<le> ?hi"
    using z reach by (simp_all add: le_divide_eq divide_le_eq mult.commute algebra_simps)
  have "fst z \<in> set_of ?E"
    using plus_in_intervalI[OF X times_in_intervalI[OF minus_in_intervalI[OF in_interval_to_interval Y]
      box_iv_sound[OF v]], of ?r] reach by simp
  then have rung: "wall_rung (wl_rung W) z"
    using z out by (cases "wl_rung W") (auto simp: wall_rung_def rung_contains_def set_of_eq intro: order_trans)
  show ?thesis using y x_bounds neg stat rung z by blast
qed

definition wall_shot_at where
  "wall_shot_at W S p \<longleftrightarrow> (\<exists>x y z T.
    fst (wl_y W) < y \<and> y < snd (wl_y W) \<and>
    fst (wl_x W) \<le> x \<and> x \<le> snd (wl_x W) \<and>
    hessian_det x y < 0 \<and> gradient_flow_field (x,y) = 0 \<and> 0 \<le> T \<and>
    {..T} \<subseteq> gradient.existence_ivl 0 z \<and>
    (gradient.flow 0 z \<longlongrightarrow> (x,y)) at_bot \<and>
    p = gradient.flow 0 z T \<and> wall_rung S p \<and> snd z = fst (wl_rung W) \<and>
    wall_past_cone y x (fst (wl_rung W)) (fst (wl_slopes W)) (snd (wl_slopes W)) z \<and>
    (\<forall>t\<in>{0..T}. 0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))))"

lemma wall_shot_forward_speed:
  assumes past: "wall_past_cone y x e lo hi z" and T: "0 \<le> T"
    and speed: "0 < T \<Longrightarrow> \<forall>t\<in>{0..T}. 0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))"
  shows "\<forall>t\<in>{0..T}. 0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))"
  using past T speed unfolding wall_past_cone_def Let_def by (cases "0 < T") force+

theorem checked_wall_shot:
  assumes launch: "wall_launch_ok pA pB W" and cells: "wall_reaches (wl_rung W) S"
  shows "\<exists>p. wall_shot_at W S p"
proof -
  from checked_wall_launch[OF launch] obtain x y z where
    saddle: "fst (wl_y W) < y" "y < snd (wl_y W)" "hessian_det x y < 0"
      "gradient_flow_field (x,y) = 0"
      "fst (wl_x W) \<le> x" "x \<le> snd (wl_x W)"
    and z: "wall_rung (wl_rung W) z" "{..0} \<subseteq> gradient.existence_ivl 0 z"
      "(gradient.flow 0 z \<longlongrightarrow> (x,y)) at_bot"
      "wall_past_cone y x (fst (wl_rung W)) (fst (wl_slopes W)) (snd (wl_slopes W)) z" by blast
  from cells z(1) obtain T where T: "0 \<le> T" "T \<in> gradient.existence_ivl 0 z"
    "wall_rung S (gradient.flow 0 z T)"
    "0 < T \<Longrightarrow> \<forall>t\<in>{0..T}. 0 < Fb (fst (gradient.flow 0 z t)) (snd (gradient.flow 0 z t))"
    unfolding wall_reaches_def by blast
  have positive: "{0..T} \<subseteq> gradient.existence_ivl 0 z"
    using gradient.closed_segment_subset_existence_ivl[OF T(2)] T(1)
    by (simp add: closed_segment_eq_real_ivl)
  have "{..T} \<subseteq> gradient.existence_ivl 0 z"
  proof
    fix t assume "t \<in> {..T}"
    then have "t \<in> {..0} \<or> t \<in> {0..T}" by auto
    with z(2) positive show "t \<in> gradient.existence_ivl 0 z" by blast
  qed
  moreover have "snd z = fst (wl_rung W)"
    using z(1) by (cases "wl_rung W") (simp add: wall_rung_def rung_contains_def)
  ultimately show ?thesis using saddle z T wall_shot_forward_speed[OF z(4) T(1,4)]
    unfolding wall_shot_at_def by blast
qed

end

lemma wall_shot_order_at_section:
  assumes U: "\<exists>p. model.wall_shot_at A B W R p"
    and S: "\<exists>q. model.wall_shot_at D E V H q"
    and separated: "snd (snd R) < fst (snd H)"
  shows "\<exists>p q. model.wall_shot_at A B W R p \<and> model.wall_shot_at D E V H q
    \<and> fst p < fst q"
proof -
  from U S obtain p q where p: "model.wall_shot_at A B W R p"
    and q: "model.wall_shot_at D E V H q" by blast
  have P: "wall_rung R p" and Q: "wall_rung H q"
    using p q unfolding model.wall_shot_at_def by blast+
  have p': "fst p \<le> snd (snd R)"
    using P by (cases R; cases "snd R") (simp add: wall_rung_def rung_contains_def)
  have q': "fst (snd H) \<le> fst q"
    using Q by (cases H; cases "snd H") (simp add: wall_rung_def rung_contains_def)
  show ?thesis using p q p' q' separated by (intro exI[of _ p] exI[of _ q]) auto
qed

ML_file "Wall_Cell_Data.ML"

end
