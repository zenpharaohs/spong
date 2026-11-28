theory Residual_Energy
  imports Residual_Int
begin

section \<open>Integer evaluation of the squared-defect primitive\<close>

fun res_imul :: "int list \<Rightarrow> int list \<Rightarrow> int list" where
  "res_imul [] q = []"
| "res_imul p [] = []"
| "res_imul (c # cs) q = res_iadd (map ((*) c) q) (0 # res_imul cs q)"

lemma res_imul_real [simp]:
  "res_of_ints (res_imul p q) = pmul (res_of_ints p) (res_of_ints q)"
  by (induction p q rule: res_imul.induct) simp_all

fun res_integer_primitive :: "int \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list" where
  "res_integer_primitive m i [] = []"
| "res_integer_primitive m i (x # xs) =
     (m div int i)*x # res_integer_primitive m (Suc i) xs"

definition res_primitive_scale_ok where
  "res_primitive_scale_ok m n \<longleftrightarrow> 0 < m \<and> list_all (\<lambda>i. int i dvd m) [1..<Suc n]"

lemma res_integral_aux_scale:
  "residual_integral_aux i (smul k p) = smul k (residual_integral_aux i p)"
  by (induction p arbitrary: i) (simp_all add: mult.assoc)

lemma res_integer_primitive_real:
  assumes i: "0 < i" and divides: "\<And>j. i \<le> j \<Longrightarrow> j < i+length p \<Longrightarrow> int j dvd m"
  shows "res_of_ints (res_integer_primitive m i p) =
    smul (of_int m) (residual_integral_aux i (res_of_ints p))"
  using i divides
proof (induction p arbitrary: i)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  have i: "i > 0" by (rule Cons.prems(1))
  have dvd: "int i dvd m" using Cons.prems(2)[of i] by simp
  have den: "(of_int (int i)::real) \<noteq> 0" using i by simp
  have prod: "int i * (m div int i) = m" using dvd by (simp add: dvd_mult_div_cancel)
  have "(of_int (m div int i)::real) = of_int m / real i"
    using arg_cong[OF prod, of "of_int :: int \<Rightarrow> real"] den
    by (simp add: field_simps)
  moreover have "res_of_ints (res_integer_primitive m (Suc i) cs) =
    smul (of_int m) (residual_integral_aux (Suc i) (res_of_ints cs))"
    by (rule Cons.IH) (use Cons.prems in auto)
  ultimately show ?case by (simp add: mult_ac)
qed

lemma res_integer_energy_real:
  assumes exact: "res_of_ints q = smul (of_int d) defect"
    and scale: "res_primitive_scale_ok m (length (res_imul q q))"
  shows "res_of_ints (0 # res_integer_primitive m 1 (res_imul q q)) =
    smul (of_int m * (of_int d)^2) (residual_integral (pmul defect defect))"
proof -
  have all: "\<forall>j\<in>set [1..<Suc (length (res_imul q q))]. int j dvd m"
    using scale unfolding res_primitive_scale_ok_def list_all_iff by blast
  have divides: "int j dvd m" if "1 \<le> j" "j < 1 + length (res_imul q q)" for j
  proof -
    have lt: "j < Suc (length (res_imul q q))" using that(2) by simp
    have "j \<in> {1..<Suc (length (res_imul q q))}" using that(1) lt by (simp only: atLeastLessThan_iff)
    with all show ?thesis by (simp only: set_upt)
  qed
  have "res_of_ints (res_imul q q) = smul ((of_int d)^2) (pmul defect defect)"
    by (simp add: exact res_scale_pmul res_pmul_scale res_smul_smul power2_eq_square)
  with res_integer_primitive_real[OF _ divides]
  show ?thesis
    by (simp add: residual_integral_def res_integral_aux_scale res_smul_smul)
qed

fun res_integer_horner :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int \<times> int" where
  "res_integer_horner x d [] = (0,1)"
| "res_integer_horner x d (c # cs) =
    (let (n,k) = res_integer_horner x d cs; den = d*k in (c*den+x*n,den))"

lemma res_integer_horner_real:
  assumes d: "0 < d"
  shows "0 < snd (res_integer_horner x d p)"
    and "of_int (fst (res_integer_horner x d p))/of_int (snd (res_integer_horner x d p)) =
      pev (res_of_ints p) (of_int x/of_int d)"
proof (induction p)
  case Nil
  show "0 < snd (res_integer_horner x d [])" by simp
  show "of_int (fst (res_integer_horner x d []))/of_int (snd (res_integer_horner x d [])) =
      pev (res_of_ints []) (of_int x/of_int d)" by simp
next
  case (Cons c cs)
  obtain n k where nk: "res_integer_horner x d cs = (n,k)" by (cases "res_integer_horner x d cs")
  have k: "0 < k" using Cons.IH(1) d by (simp add: nk)
  show "0 < snd (res_integer_horner x d (c # cs))" using d k by (simp add: nk Let_def)
  show "of_int (fst (res_integer_horner x d (c # cs)))/of_int (snd (res_integer_horner x d (c # cs))) =
      pev (res_of_ints (c # cs)) (of_int x/of_int d)" using Cons.IH(2) d k
    by (simp add: nk Let_def field_simps algebra_simps)
qed

definition res_integer_energy_at where
  "res_integer_energy_at cs m d ds x =
    (let (n,k) = res_integer_horner x ds cs in of_int n/of_int (k*m*d^2))"

lemma res_integer_energy_at_eq:
  assumes exact: "res_of_ints cs = smul (of_int m * (of_int d)^2) energy"
    and pos: "0 < m" "0 < d" "0 < ds"
  shows "res_integer_energy_at cs m d ds x = pev energy (of_int x/of_int ds)"
proof -
  obtain n k where nk: "res_integer_horner x ds cs = (n,k)" by (cases "res_integer_horner x ds cs")
  have k: "0 < k" using res_integer_horner_real(1)[OF pos(3), of x cs] by (simp add: nk)
  have val: "(of_int n::real)/of_int k = (of_int m*(of_int d)^2)*pev energy (of_int x/of_int ds)"
    using res_integer_horner_real(2)[OF pos(3), of x cs] by (simp add: nk exact)
  show ?thesis using val pos(1,2) k unfolding res_integer_energy_at_def nk
    by (simp add: field_simps algebra_simps)
qed

end
