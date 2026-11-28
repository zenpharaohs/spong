theory Residual_Int
  imports Residual_Check
begin

section \<open>Integer signs on rational intervals\<close>

fun res_iadd :: "int list \<Rightarrow> int list \<Rightarrow> int list" where
  "res_iadd [] q = q"
| "res_iadd p [] = p"
| "res_iadd (x # p) (y # q) = (x+y) # res_iadd p q"

abbreviation "res_of_ints \<equiv> map (of_int :: int \<Rightarrow> real)"

lemma res_iadd_real [simp]: "res_of_ints (res_iadd p q) = padd (res_of_ints p) (res_of_ints q)"
  by (induction p q rule: res_iadd.induct) simp_all

lemma res_iscale_real [simp]: "res_of_ints (map ((*) n) p) = smul (of_int n) (res_of_ints p)"
  by (simp add: smul_def map_map)

lemmas res_iscale_real_comp [simp] = res_iscale_real[unfolded map_map]

lemma res_smul_padd:
  "smul k (padd p q) = padd (smul k p) (smul k q)"
  by (induction p q rule: padd.induct) (simp_all add: smul_def distrib_left)

lemma res_smul_smul: "smul k (smul m p) = smul (k*m) p"
  by (simp add: smul_def map_map mult.assoc)

lemma res_smul_simps [simp]:
  "smul k [] = []" "smul k (c # cs) = k*c # smul k cs"
  by (simp_all add: smul_def)

lemma res_pmul_scale:
  "pmul p (smul k q) = smul k (pmul p q)"
proof (induction p)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  then show ?case
    by (cases q) (simp_all add: res_smul_padd res_smul_smul mult.left_commute mult.commute)
qed

lemma res_scale_pmul:
  "pmul (smul k p) q = smul k (pmul p q)"
proof (induction p)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  then show ?case
    by (cases q) (simp_all add: res_smul_padd res_smul_smul mult.assoc)
qed

fun res_ilinear :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int list" where
  "res_ilinear l h [] = []"
| "res_ilinear l h (c # cs) =
    res_iadd (map ((*) l) (c # cs)) (0 # map ((*) h) (c # cs))"

lemma res_ilinear_real [simp]:
  "res_of_ints (res_ilinear l h p) = pmul [of_int l,of_int h] (res_of_ints p)"
  by (cases p) simp_all

fun res_iaffine :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int \<times> int list" where
  "res_iaffine l h d [] = (1,[])"
| "res_iaffine l h d (c # cs) =
    (let (m,q) = res_iaffine l h d cs; k = d*m
      in (k, res_iadd [c*k] (res_ilinear l h q)))"

lemma res_iaffine_real:
  assumes d: "d \<noteq> 0"
  shows "res_of_ints (snd (res_iaffine l h d p)) = smul (of_int (fst (res_iaffine l h d p)))
    (pcomp (res_of_ints p) [of_int l/of_int d, of_int h/of_int d])"
proof (induction p)
  case Nil
  then show ?case by (simp add: smul_def)
next
  case (Cons c cs)
  obtain m q where mq: "res_iaffine l h d cs = (m,q)" by (cases "res_iaffine l h d cs")
  have lh: "[of_int l, of_int h] = smul (of_int d) [of_int l/of_int d, of_int h/of_int d]"
    using d by (simp add: smul_def)
  have "pmul [of_int l, of_int h] (res_of_ints q) =
       smul (of_int d*of_int m) (pmul [of_int l/of_int d, of_int h/of_int d]
        (pcomp (res_of_ints cs) [of_int l/of_int d, of_int h/of_int d]))"
    using Cons.IH unfolding mq prod.sel
    by (simp only: lh res_scale_pmul res_pmul_scale res_smul_smul mult.commute)
  then show ?case
    by (simp only: res_iaffine.simps mq prod.case Let_def prod.sel res_iadd_real res_ilinear_real
        list.map of_int_mult pcomp.simps res_smul_padd res_smul_simps mult_ac)
qed

lemma res_iaffine_positive:
  "0 < d \<Longrightarrow> 0 < fst (res_iaffine l h d p)"
  by (induction p) (auto simp: Let_def split: prod.splits)

fun res_itwist :: "int list \<Rightarrow> int list \<Rightarrow> int list" where
  "res_itwist g [] = g"
| "res_itwist g (c # p) = res_itwist (res_iadd [c] (res_iadd (g@[0]) (0#g))) p"

lemma res_itwist_real [simp]:
  "res_of_ints (res_itwist g p) = tsh (res_of_ints g) (res_of_ints p)"
  by (induction p arbitrary: g) simp_all

lemma res_tsh_scale:
  "tsh (smul k g) (smul k p) = smul k (tsh g p)"
proof (induction p arbitrary: g)
  case Nil
  then show ?case by (simp add: smul_def)
next
  case (Cons c p)
  have cons: "smul k (c # p) = k*c # smul k p" by (simp add: smul_def)
  have append: "smul k g @ [0] = smul k (g@[0])" by (simp add: smul_def)
  have head: "0 # smul k g = smul k (0#g)" by (simp add: smul_def)
  have single: "[k*c] = smul k [c]" by (simp add: smul_def)
  show ?case unfolding cons tsh.simps
    by (simp only: append head single res_smul_padd[symmetric] Cons.IH)
qed

lemma res_pos1_scale:
  assumes "0 < k"
  shows "pos1 (smul k p) = pos1 p"
proof -
  have "tsh [] (smul k p) = smul k (tsh [] p)" using res_tsh_scale[of k "[]" p] by simp
  then show ?thesis using assms by (simp add: pos1_def smul_def list_all_iff zero_less_mult_iff)
qed

definition res_ipos1 where
  "res_ipos1 p = (p \<noteq> [] \<and> list_all ((<) 0) (res_itwist [] p))"

lemma res_ipos1_eq: "res_ipos1 p = pos1 (res_of_ints p)"
proof -
  have "list_all ((<) 0) (res_itwist [] p) = list_all ((<) (0::real)) (res_of_ints (res_itwist [] p))"
    by (simp add: list_all_iff del: res_itwist_real)
  then show ?thesis by (simp add: res_ipos1_def pos1_def)
qed

definition res_ipos_on where
  "res_ipos_on p l u d =
    (l < u \<and> res_ipos1 (snd (res_iaffine l (u-l) d p)))"

lemma res_ipos_on_eq:
  assumes "0 < d"
  shows "res_ipos_on p l u d = pos_on 0 (res_of_ints p) (of_int l/of_int d) (of_int u/of_int d)"
proof -
  have neq: "d \<noteq> 0" and dr: "0 < (of_int d::real)" using assms by simp_all
  have frac: "(of_int u::real)/of_int d-of_int l/of_int d = of_int (u-l)/of_int d"
    by (simp add: diff_divide_distrib)
  have pos: "0 < (of_int (fst (res_iaffine l (u-l) d p))::real)"
    using res_iaffine_positive[OF assms, of l "u-l" p] by simp
  show ?thesis unfolding res_ipos_on_def pos_on_def pos01.simps frac res_ipos1_eq res_iaffine_real[OF neq]
    using assms by (simp add: res_pos1_scale[OF pos] divide_less_cancel)
qed

end
