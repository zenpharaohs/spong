theory Stable_Scaled_Fences
  imports Stable_Connection
begin

datatype scaled_ascent_cell = SCell int int int int int int int int int int int int

definition scaled_rat :: "int \<Rightarrow> int \<Rightarrow> real" where
  "scaled_rat d n = of_int n / of_int d"

fun decode_ascent_cell where
  "decode_ascent_cell (SCell d e x h la lb lc ua ub uc l u) =
    ACell (scaled_rat d x) (scaled_rat d h) (map (scaled_rat e) [la,lb,lc])
      (map (scaled_rat e) [ua,ub,uc]) (scaled_rat e l) (scaled_rat e u)"

lemma scaled_decode_rat:
  "scaled_decode (d,cs) = map (scaled_rat d) cs"
  by (simp add: scaled_decode_def smul_def scaled_rat_def divide_inverse mult.commute)

abbreviation "scale_positive X \<equiv> 0 < fst X"

definition scaled_affine_test where
  "scaled_affine_test d P I = integer_pos01 d (scaled_comp P I)"

lemma scaled_affine_test_eq:
  assumes "scale_positive P" "scale_positive I"
  shows "scaled_affine_test d P I = pos01 d (pcomp (scaled_decode P) (scaled_decode I))"
proof -
  have "scale_positive (scaled_comp P I)" using assms by (simp add: mult_pos_pos)
  then show ?thesis
    using assms by (simp add: scaled_affine_test_def integer_pos01_eq)
qed

definition scaled_horizontal where
  "scaled_horizontal A B X = scaled_times 2
      (scaled_add B (scaled_times (-1) (scaled_mul X A)))"

lemma scaled_horizontal_eq:
  assumes "scale_positive A" "scale_positive B" "0 < d"
  shows "scaled_decode (scaled_horizontal A B (d,[x])) =
    fa_p (scaled_decode A) (scaled_decode B) [scaled_rat d x] [0,1]"
  using assms by (simp add: scaled_horizontal_def scaled_decode_rat fa_p_def psub_def smul_padd smul_smul_eq)

definition scaled_wall_test where
  "scaled_wall_test d A B X Y k =
    integer_pos01 d (scaled_times k (scaled_cross A B X Y))"

lemma scaled_wall_test_eq:
  assumes pos: "scale_positive A" "scale_positive B" "scale_positive X" "scale_positive Y"
  shows "scaled_wall_test d A B X Y k =
    cross_pos01 d (scaled_decode A) (scaled_decode B) (scaled_decode X) (scaled_decode Y) k"
proof -
  have s: "scale_positive (scaled_times k (scaled_cross A B X Y))"
    using pos by (simp add: scaled_cross_def Let_def mult_pos_pos)
  have nz: "fst A \<noteq> 0" "fst B \<noteq> 0" "fst X \<noteq> 0" "fst Y \<noteq> 0" using pos by auto
  show ?thesis
    by (simp add: scaled_wall_test_def integer_pos01_eq[OF s] scaled_cross_decode[OF nz] cross_pos01_eq)
qed

fun scaled_ascent_cell_ok where
  "scaled_ascent_cell_ok A B (SCell d e x h la lb lc ua ub uc l u) =
    (0 < d \<and> 0 < e \<and> 0 < h \<and> l < u \<and>
      control_range (map (scaled_rat e) [la,lb,lc]) (scaled_rat e l) (scaled_rat e u) \<and>
      control_range (map (scaled_rat e) [ua,ub,uc]) (scaled_rat e l) (scaled_rat e u) \<and>
      scaled_affine_test 10 (scaled_times (-1) A) (e,[l,u-l]) \<and>
      scaled_affine_test 10 (scaled_horizontal A B (d,[x])) (e,[l,u-l]) \<and>
      scaled_wall_test 10 A B (d,[x,h]) (e,[la,lb,lc]) 1 \<and>
      scaled_wall_test 10 A B (d,[x,h]) (e,[ua,ub,uc]) (-1))"

lemma scaled_ascent_cell_sound:
  assumes "scale_positive A" "scale_positive B" "scaled_ascent_cell_ok A B C"
  shows "ascent_cell_ok (scaled_decode A) (scaled_decode B) (decode_ascent_cell C)"
proof (cases C)
  case (SCell d e x h la lb lc ua ub uc l u)
  with assms(3) have d: "0 < d" and e: "0 < e" by simp_all
  have pd: "scale_positive (d,cs)" for cs using d by simp
  have pe: "scale_positive (e,cs)" for cs using e by simp
  have na: "scale_positive (scaled_times (-1) A)" using assms(1) by simp
  have fa: "scale_positive (scaled_horizontal A B (d,[x]))"
    using assms(1,2) d by (simp add: scaled_horizontal_def mult_pos_pos)
  show ?thesis using assms(3)
    unfolding SCell scaled_ascent_cell_ok.simps decode_ascent_cell.simps ascent_cell_ok.simps
    using d e
    by (simp add: scaled_affine_test_eq[OF na pe] scaled_affine_test_eq[OF fa pe]
      scaled_wall_test_eq[OF assms(1,2) pd pe] scaled_horizontal_eq[OF assms(1,2) d]
      scaled_decode_rat scaled_rat_def affine_sign_eq pos_on_def divide_less_cancel
      diff_divide_distrib)
qed

fun scaled_ascent_cells_ok where
  "scaled_ascent_cells_ok A B R [] S = rung_subset R S"
| "scaled_ascent_cells_ok A B R (C # cs) S =
    (rung_subset R (cell_in (decode_ascent_cell C)) \<and> scaled_ascent_cell_ok A B C \<and>
     scaled_ascent_cells_ok A B (cell_out (decode_ascent_cell C)) cs S)"

theorem scaled_ascent_cells_sound:
  assumes "scale_positive A" "scale_positive B" "scaled_decode A = A'" "scaled_decode B = B'"
    "scaled_ascent_cells_ok A B R cs S"
  shows "ascent_cells_ok A' B' R (map decode_ascent_cell cs) S"
  using assms(5) unfolding assms(3,4)[symmetric]
  by (induction cs arbitrary: R) (auto intro: scaled_ascent_cell_sound[OF assms(1,2)])

ML_file "Stable_Fence_Data.ML"

end
