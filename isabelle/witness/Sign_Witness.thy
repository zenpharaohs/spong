theory Sign_Witness
  imports Spong_Uphill.Poly01
begin

text \<open>
  The producer clears denominators and supplies a subdivision tree with
  Bernstein coefficients at the leaves. The checker binds the integer
  polynomial to the original polynomial, then works entirely over integers.
\<close>

fun int_add :: "int list \<Rightarrow> int list \<Rightarrow> int list" where
  "int_add [] ys = ys"
| "int_add xs [] = xs"
| "int_add (x # xs) (y # ys) = (x + y) # int_add xs ys"

lemma int_add_real [simp]:
  "map real_of_int (int_add xs ys) = padd (map real_of_int xs) (map real_of_int ys)"
  by (induction xs ys rule: int_add.induct) simp_all

fun int_bernstein :: "int list \<Rightarrow> int list \<Rightarrow> int list" where
  "int_bernstein g [] = g"
| "int_bernstein g (c # cs) =
    int_bernstein (int_add [c] (int_add (g @ [0]) (0 # g))) cs"

lemma int_bernstein_real [simp]:
  "map real_of_int (int_bernstein g cs) = tsh (map real_of_int g) (map real_of_int cs)"
  by (induction cs arbitrary: g) simp_all

fun int_half :: "int list \<Rightarrow> int list" where
  "int_half [] = []"
| "int_half (c # cs) = (2 ^ length (c # cs) * c) # int_half cs"

lemma int_half_ev:
  "pev (map real_of_int (int_half cs)) t =
    2 ^ length cs * pev (map real_of_int cs) (t / 2)"
  by (induction cs) (simp_all add: algebra_simps)

fun int_shift :: "int list \<Rightarrow> int list" where
  "int_shift [] = []"
| "int_shift (c # cs) =
    (let q = int_shift cs in int_add [c] (int_add q (0 # q)))"

lemma int_shift_ev:
  "pev (map real_of_int (int_shift cs)) t = pev (map real_of_int cs) (t + 1)"
  by (induction cs) (simp_all add: Let_def algebra_simps)

datatype sign_tree = Sign_Leaf "int list" | Sign_Split sign_tree sign_tree

fun sign_replay :: "int list \<Rightarrow> sign_tree \<Rightarrow> bool" where
  "sign_replay cs (Sign_Leaf g) =
    (g \<noteq> [] \<and> list_all (\<lambda>x. 0 < x) g \<and> int_bernstein [] cs = g)"
| "sign_replay cs (Sign_Split l r) =
    (let h = int_half cs in sign_replay h l \<and> sign_replay (int_shift h) r)"

lemma sign_replay_sound:
  assumes "sign_replay cs w" "0 \<le> t" "t \<le> 1"
  shows "0 < pev (map real_of_int cs) t"
  using assms
proof (induction w arbitrary: cs t)
  case (Sign_Leaf g)
  then have "g \<noteq> []" "list_all (\<lambda>x. 0 < x) g" "int_bernstein [] cs = g" by simp_all
  then have "map real_of_int cs \<noteq> []"
    and "list_all (\<lambda>x. 0 < x) (map real_of_int g)"
    by (auto simp: list_all_iff)
  moreover have "tsh [] (map real_of_int cs) = map real_of_int g"
    using Sign_Leaf.prems(1) int_bernstein_real[of "[]" cs] by simp
  ultimately have "pos1 (map real_of_int cs)" by (simp add: pos1_def)
  then show ?case by (rule pos1_sound[OF _ Sign_Leaf.prems(2,3)])
next
  case (Sign_Split l r)
  let ?h = "int_half cs"
  have l: "sign_replay ?h l" and r: "sign_replay (int_shift ?h) r"
    using Sign_Split.prems(1) by (simp_all add: Let_def)
  show ?case
  proof (cases "t \<le> 1/2")
    case True
    have "0 < pev (map real_of_int ?h) (2*t)"
      by (rule Sign_Split.IH(1)[OF l]) (use True Sign_Split.prems in auto)
    then show ?thesis by (simp add: int_half_ev zero_less_mult_iff)
  next
    case False
    have "0 < pev (map real_of_int (int_shift ?h)) (2*t-1)"
      by (rule Sign_Split.IH(2)[OF r]) (use False Sign_Split.prems in auto)
    then show ?thesis by (simp add: int_shift_ev int_half_ev zero_less_mult_iff)
  qed
qed

fun trim_sign_poly :: "real list \<Rightarrow> real list" where
  "trim_sign_poly [] = []"
| "trim_sign_poly (c # cs) =
    (let r = trim_sign_poly cs in if c = 0 \<and> r = [] then [] else c # r)"

lemma pev_trim_sign_poly [simp]: "pev (trim_sign_poly p) t = pev p t"
proof (induction p)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  then show ?case by (cases "trim_sign_poly cs = []") (simp_all add: Let_def)
qed

definition sign_binding :: "real list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "sign_binding p d cs = (0 < d \<and> smul (real_of_int d) (trim_sign_poly p) = map real_of_int cs)"

theorem bound_sign_witness:
  assumes "sign_binding p d cs" "sign_replay cs w" "0 \<le> t" "t \<le> 1"
  shows "0 < pev p t"
proof -
  from assms(1) have "0 < d" "smul (real_of_int d) (trim_sign_poly p) = map real_of_int cs"
    by (simp_all add: sign_binding_def)
  then have "0 < real_of_int d * pev p t"
    using sign_replay_sound[OF assms(2-4)] by (metis pev_smul pev_trim_sign_poly)
  then show ?thesis using \<open>0 < d\<close> by (simp add: zero_less_mult_iff)
qed

end
