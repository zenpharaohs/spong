theory Pocket3_D10_Barriers
  imports "Spong_Residual_Replay.Wall_Uniform" "HOL-Library.Code_Target_Numeral"
begin

datatype rectangle_side = Amp_Low | Amp_High | B_Low | B_High

context model
begin

lemma below_roof_rectangle:
  assumes orb: "orbit_on {t0..T} a b"
    and time: "t0 \<le> T"
    and start: "0 \<le> a t0" "a t0 \<le> m" "l \<le> b t0" "b t0 \<le> r"
    and roof: "L (a t0) (b t0) < C"
    and right: "pev pB r = 0" "0 \<le> pev pA r"
    and cap: "\<And>y. l \<le> y \<Longrightarrow> y \<le> r \<Longrightarrow> pev pB y < m * pev pA y"
    and left: "0 < 2 * pev (pder pB) l"
        "0 < 2 * pev (pder pB) l - m * pev (pder pA) l"
  shows "l \<le> b T"
proof -
  let ?u = "\<lambda>j. case j of Amp_Low \<Rightarrow> -1 | Amp_High \<Rightarrow> 1 | B_Low \<Rightarrow> 0 | B_High \<Rightarrow> 0"
  let ?v = "\<lambda>j. case j of Amp_Low \<Rightarrow> 0 | Amp_High \<Rightarrow> 0 | B_Low \<Rightarrow> -1 | B_High \<Rightarrow> 1"
  let ?w = "\<lambda>j. case j of Amp_Low \<Rightarrow> 0 | Amp_High \<Rightarrow> -m | B_Low \<Rightarrow> l | B_High \<Rightarrow> -r"
  have univ: "(UNIV :: rectangle_side set) = {Amp_Low,Amp_High,B_Low,B_High}"
    by (rule set_eqI) (case_tac x; simp)
  have fin: "finite (UNIV :: rectangle_side set)" by (simp add: univ)
  have all: "?u B_Low * a T + ?v B_Low * b T + ?w B_Low \<le> 0"
  proof (rule level_band_cell[where J = UNIV and \<alpha> = "?u" and \<beta> = "?v" and \<gamma> = "?w"
        and j = B_Low,
        OF fin orb _ order_refl order_refl _ _ time order_refl])
    fix j :: rectangle_side assume "j \<in> UNIV"
    show "?u j * a t0 + ?v j * b t0 + ?w j \<le> 0"
      using start by (cases j) simp_all
  next
    fix j :: rectangle_side and x y
    assume "j \<in> UNIV" and lower: "L (a T) (b T) \<le> L x y" and upper: "L x y \<le> L (a t0) (b t0)"
      and everywhere: "\<And>k. k \<in> UNIV \<Longrightarrow> ?u k * x + ?v k * y + ?w k \<le> 0"
      and boundary: "?u j * x + ?v j * y + ?w j = 0"
    have below: "L x y < C" using upper roof by linarith
    have bounds: "0 \<le> x" "x \<le> m" "l \<le> y" "y \<le> r"
      using everywhere[of Amp_Low] everywhere[of Amp_High] everywhere[of B_Low] everywhere[of B_High]
      by simp_all
    have pos: "0 < x" using below bounds(1) by (auto simp: L_def le_less)
    have inward: "?u j * Fa x y + ?v j * Fb x y < 0"
    proof (cases j)
      case Amp_Low
      with boundary pos show ?thesis by simp
    next
      case Amp_High
      with boundary have "x = m" by simp
      with cap[OF bounds(3,4)] Amp_High show ?thesis by (simp add: Fa_def)
    next
      case B_Low
      with boundary have y: "y = l" by simp
      have v: "0 < 2 * pev (pder pB) l - x * pev (pder pA) l"
      proof (cases "0 \<le> pev (pder pA) l")
        case True
        from mult_right_mono[OF bounds(2) True] left(2) show ?thesis by linarith
      next
        case False
        then have "x * pev (pder pA) l \<le> 0" using bounds(1) by (intro mult_nonneg_nonpos) auto
        with left(1) show ?thesis by linarith
      qed
      from mult_pos_pos[OF pos v] B_Low y show ?thesis
        by (simp add: Fb_def power2_eq_square algebra_simps)
    next
      case B_High
      with boundary have "y = r" by simp
      with below right have "C + x^2 * pev pA r < C" by (simp add: L_def)
      moreover have "0 \<le> x^2 * pev pA r" using right(2) by simp
      ultimately show ?thesis by linarith
    qed
    show "?u j * (2 * pev pB y - 2 * x * pev pA y) +
        ?v j * (2 * x * pev (pder pB) y - x^2 * pev (pder pA) y) < 0"
      using inward by (simp only: Fa_def Fb_def)
  qed simp
  from all show ?thesis by simp
qed

end

definition pocket_barrier_ok where
  "pocket_barrier_ok A B l u v m \<longleftrightarrow>
     l < u \<and> u < v \<and> 0 < m \<and> root_ok 4 B u v False \<and>
     pos_on 4 A l v \<and> pos_on 4 (psub (smul m A) B) l v \<and>
     0 < 2 * pev (pder B) l \<and> 0 < 2 * pev (pder B) l - m * pev (pder A) l"

context
  fixes A B :: "real list" and Lambda C :: real
begin

interpretation F: model "smul Lambda A" B C .

theorem checked_pocket_barrier:
  assumes ok: "pocket_barrier_ok A B l u v m"
  shows "\<exists>!r. u < r \<and> r < v \<and> pev B r = 0"
  and "0 < Lambda \<Longrightarrow> u < r \<Longrightarrow> r < v \<Longrightarrow> pev B r = 0 \<Longrightarrow>
    F.orbit_on {t0..T} a b \<Longrightarrow> t0 \<le> T \<Longrightarrow>
    0 \<le> a t0 \<Longrightarrow> a t0 \<le> m / Lambda \<Longrightarrow> l \<le> b t0 \<Longrightarrow> b t0 \<le> r \<Longrightarrow>
    F.L (a t0) (b t0) < C \<Longrightarrow> l \<le> b T"
proof -
  from ok have c: "l < u" "u < v" "0 < m" "root_ok 4 B u v False"
    "pos_on 4 A l v" "pos_on 4 (psub (smul m A) B) l v"
    "0 < 2 * pev (pder B) l" "0 < 2 * pev (pder B) l - m * pev (pder A) l"
    by (simp_all add: pocket_barrier_ok_def)
  show "\<exists>!r. u < r \<and> r < v \<and> pev B r = 0"
    by (rule conjunct1[OF root_ok_sound[OF c(4,2)]])
  assume p: "0 < Lambda" and r: "u < r" "r < v" "pev B r = 0"
    and orb: "F.orbit_on {t0..T} a b" and time: "t0 \<le> T"
    and a: "0 \<le> a t0" "a t0 \<le> m / Lambda" and b: "l \<le> b t0" "b t0 \<le> r"
    and roof: "F.L (a t0) (b t0) < C"
  have lr: "l \<le> r" and rv: "r \<le> v" using c(1) r by linarith+
  have A: "0 \<le> pev (smul Lambda A) r"
    using pos_on_sound[OF c(5) lr rv] p by simp
  have cap: "pev B y < (m / Lambda) * pev (smul Lambda A) y"
    if "l \<le> y" "y \<le> r" for y
  proof -
    have "y \<le> v" using that r by linarith
    from pos_on_sound[OF c(6) that(1) this] p show ?thesis
      by (simp add: field_simps)
  qed
  have left: "0 < 2 * pev (pder B) l - (m / Lambda) * pev (pder (smul Lambda A)) l"
    using c(8) p by (simp add: wall_pder_smul field_simps)
  show "l \<le> b T"
    by (rule F.below_roof_rectangle[OF orb time a b roof r(3) A cap c(7) left])
qed

end

definition g :: "real list" where "g = fold pmul [[(-1), 1], [(1/4), 1], [(1/16), 1], [(-1/64), 1], [(1/256), 1], [(1/1024), 1], [(-1/4096), 1], [(1/16384), 1], [(1/65536), 1], [(-1/262144), 1]] [1]"
definition moment :: "nat \<Rightarrow> real" where
  "moment n = 20 * (1 - (19 / 20)^(Suc n)) / real (Suc n)"
definition weight where
  "weight k P = map (\<lambda>(i,a). moment (i+k) * a) (zip [0..<length P] P)"
definition design_A where "design_A = weight 0 (pmul g g)"
definition design_B where "design_B = weight 1 g"
definition design_C where "design_C = moment 2"

lemma pocket1_checked: "pocket_barrier_ok design_A (smul (-1) design_B) (7/100000) (25018129/100000000000) (2501813/10000000000) 7878006000000000000000000"
  unfolding design_A_def design_B_def g_def weight_def moment_def by eval
lemmas pocket1_barrier = checked_pocket_barrier[OF pocket1_checked]

lemma pocket2_checked: "pocket_barrier_ok design_A (smul (1) design_B) (19/2000) (160011759/10000000000) (2000147/125000000) 8501476800000000"
  unfolding design_A_def design_B_def g_def weight_def moment_def by eval
lemmas pocket2_barrier = checked_pocket_barrier[OF pocket2_checked]

lemma pocket3_checked: "pocket_barrier_ok design_A (smul (-1) design_B) (3/4) (5117321519/5000000000) (63966519/62500000) (41975257/1000000)"
  unfolding design_A_def design_B_def g_def weight_def moment_def by eval
lemmas pocket3_barrier = checked_pocket_barrier[OF pocket3_checked]

end
