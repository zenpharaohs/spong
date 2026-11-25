theory Integer_Sign
  imports Scaled_Fence
begin

lemma map_int_scale:
  "map real_of_int (int_scale k p) = smul (real_of_int k) (map real_of_int p)"
  by (simp add: int_scale_def smul_def map_map o_def)

lemma map_int_mul:
  "map real_of_int (int_mul p q) = pmul (map real_of_int p) (map real_of_int q)"
  by (induction p q rule: int_mul.induct) (simp_all add: map_int_scale)

lemma smul_smul_eq: "smul a (smul b p) = smul (a*b) p"
  by (simp add: smul_def map_map o_def mult.assoc)

lemma smul_Cons: "smul k (x # xs) = k*x # smul k xs"
  by (simp add: smul_def)

lemma smul_Nil [simp]: "smul k [] = []"
  by (simp add: smul_def)

lemma smul_append: "smul k (p @ q) = smul k p @ smul k q"
  by (simp add: smul_def)

lemma smul_pmul_r: "pmul p (smul k q) = smul k (pmul p q)"
  by (induction p q rule: pmul.induct)
    (simp_all add: smul_Cons smul_padd smul_smul_eq mult.commute)

lemma pmul_commute_list: "pmul (smul k p) q = smul k (pmul p q)"
  by (induction p q rule: pmul.induct)
    (simp_all add: smul_Cons smul_padd smul_smul_eq)

lemma inverse_scale_left:
  fixes a b :: real
  assumes "a \<noteq> 0"
  shows "inverse (a*b) * a = inverse b"
proof -
  have "inverse (a*b) * a = (inverse a * a) * inverse b"
    by (simp add: ac_simps)
  with assms show ?thesis by simp
qed

lemma inverse_scale_right:
  fixes a b :: real
  assumes "b \<noteq> 0"
  shows "inverse (a*b) * b = inverse a"
  using inverse_scale_left[OF assms, of a] by (simp add: mult.commute)

lemma scaled_add_decode [simp]:
  "fst p \<noteq> 0 \<Longrightarrow> fst q \<noteq> 0 \<Longrightarrow>
    scaled_decode (scaled_add p q) = padd (scaled_decode p) (scaled_decode q)"
  by (simp add: scaled_decode_def scaled_add_def map_int_scale smul_padd smul_smul_eq
      inverse_scale_left inverse_scale_right del: inverse_mult_distrib)

lemma scaled_times_decode [simp]:
  "scaled_decode (scaled_times k p) = smul (real_of_int k) (scaled_decode p)"
  by (simp add: scaled_decode_def scaled_times_def map_int_scale smul_smul_eq mult.commute)

lemma scaled_mul_decode [simp]:
  "scaled_decode (scaled_mul p q) = pmul (scaled_decode p) (scaled_decode q)"
  by (simp add: scaled_decode_def scaled_mul_def map_int_mul pmul_commute_list smul_pmul_r
      smul_smul_eq inverse_mult_distrib mult.commute)

lemma scaled_horner_decode:
  "fst q \<noteq> 0 \<Longrightarrow> scaled_decode (scaled_horner cs q) =
    pcomp (map real_of_int cs) (scaled_decode q)"
  by (induction cs) (simp_all add: scaled_decode_def[of "(1, [])"]
      scaled_decode_def[of "(1, [_])"] smul_def)

lemma pcomp_smul: "pcomp (smul k p) q = smul k (pcomp p q)"
  by (induction p) (simp_all add: smul_Cons smul_padd smul_pmul_r)

lemma scaled_comp_decode [simp]:
  assumes "fst q \<noteq> 0"
  shows "scaled_decode (scaled_comp p q) = pcomp (scaled_decode p) (scaled_decode q)"
proof -
  let ?h = "scaled_horner (snd p) q"
  have "scaled_decode (scaled_comp p q) = smul (inverse (real_of_int (fst p))) (scaled_decode ?h)"
    by (simp add: scaled_comp_def scaled_decode_def smul_smul_eq Let_def inverse_mult_distrib)
  then show ?thesis
    by (simp add: scaled_horner_decode[OF assms] scaled_decode_def[of p] pcomp_smul)
qed

lemma scaled_cross_decode:
  "fst A \<noteq> 0 \<Longrightarrow> fst B \<noteq> 0 \<Longrightarrow> fst u \<noteq> 0 \<Longrightarrow> fst v \<noteq> 0
    \<Longrightarrow> scaled_decode (scaled_cross A B u v) =
      crs_p (scaled_decode A) (scaled_decode B) (scaled_decode u) (scaled_decode v)"
  by (simp add: scaled_cross_def Let_def crs_p_def fa_p_def fb_p_def psub_def
      smul_padd smul_smul_eq)

lemma tsh_smul:
  "tsh (smul k g) (smul k p) = smul k (tsh g p)"
proof (induction p arbitrary: g)
  case Nil
  then show ?case by simp
next
  case (Cons c p)
  let ?step = "padd [c] (padd (g @ [0]) (0 # g))"
  have step: "smul k ?step = padd [k*c] (padd (smul k g @ [0]) (0 # smul k g))"
    by (simp only: smul_padd smul_append smul_Cons smul_Nil mult_zero_right)
  from Cons.IH[of ?step] show ?case
    by (simp only: smul_Cons tsh.simps step)
qed

lemma pos1_scaled:
  assumes "0 < fst p"
  shows "pos1 (scaled_decode p) = (snd p \<noteq> [] \<and>
    list_all (\<lambda>x. 0 < x) (int_bernstein [] (snd p)))"
proof -
  have sm: "tsh [] (scaled_decode p) =
    smul (inverse (real_of_int (fst p))) (map real_of_int (int_bernstein [] (snd p)))"
    using tsh_smul[of "inverse (real_of_int (fst p))" "[]" "map real_of_int (snd p)"]
    by (simp add: scaled_decode_def smul_def)
  show ?thesis unfolding pos1_def sm using assms
    by (simp add: scaled_decode_def list_all_iff smul_def zero_less_mult_iff del: int_bernstein_real)
qed

fun integer_pos01 :: "nat \<Rightarrow> scaled_poly \<Rightarrow> bool" where
  "integer_pos01 0 p = (snd p \<noteq> [] \<and> list_all (\<lambda>x. 0 < x) (int_bernstein [] (snd p)))"
| "integer_pos01 (Suc n) p = (integer_pos01 0 p \<or>
    (integer_pos01 n (scaled_comp p (2, [0,1])) \<and>
     integer_pos01 n (scaled_comp p (2, [1,1]))))"

lemma integer_pos01_eq:
  "0 < fst p \<Longrightarrow> integer_pos01 d p = pos01 d (scaled_decode p)"
  by (induction d arbitrary: p)
    (simp_all add: pos1_scaled scaled_decode_def[of "(2, [0,1])"]
      scaled_decode_def[of "(2, [1,1])"] smul_def)

definition exact_rational where
  "exact_rational x = (if x \<in> range Ratreal then Some (THE q. Ratreal q = x) else None)"

lemma exact_rational_code [code]: "exact_rational (Ratreal q) = Some q"
  unfolding exact_rational_def by (simp add: the_equality)

lemma exact_rational_sound: "exact_rational x = Some q \<Longrightarrow> Ratreal q = x"
  unfolding exact_rational_def by (auto split: if_splits intro: theI)

fun scaled_encode :: "real list \<Rightarrow> scaled_poly option" where
  "scaled_encode [] = Some (1, [])"
| "scaled_encode (c # cs) = (case (exact_rational c, scaled_encode cs) of
      (Some q, Some (d, ps)) \<Rightarrow>
        (let (n,e) = quotient_of q in Some (e*d, n*d # int_scale e ps))
    | _ \<Rightarrow> None)"

lemma scaled_encode_sound: "scaled_encode xs = Some p \<Longrightarrow> 0 < fst p \<and> scaled_decode p = xs"
proof (induction xs arbitrary: p)
  case Nil
  then show ?case by (auto simp: scaled_decode_def smul_def)
next
  case (Cons c cs)
  from Cons.prems obtain q d ps n e where
    q: "exact_rational c = Some q" "scaled_encode cs = Some (d,ps)" "quotient_of q = (n,e)"
    and p: "p = (e*d, n*d # int_scale e ps)"
    by (auto split: option.splits prod.splits simp: Let_def)
  have ep: "0 < e" by (rule quotient_of_denom_pos[OF q(3)])
  have cp: "c = real_of_int n / real_of_int e"
    using exact_rational_sound[OF q(1)] quotient_of_div[OF q(3)]
    by (simp add: of_rat_divide)
  from Cons.IH[OF q(2)] have d: "0 < d" and tail: "scaled_decode (d,ps) = cs"
    by simp_all
  have head: "inverse (real_of_int e * real_of_int d) * (real_of_int n * real_of_int d) = c"
  proof -
    have "inverse (real_of_int e * real_of_int d) * (real_of_int n * real_of_int d) =
      (inverse (real_of_int e * real_of_int d) * real_of_int d) * real_of_int n"
      by (simp only: ac_simps)
    also have "... = inverse (real_of_int e) * real_of_int n"
      by (subst inverse_scale_right) (use d in simp_all)
    also have "... = c" by (simp add: cp divide_inverse mult.commute)
    finally show ?thesis .
  qed
  have scale: "inverse (real_of_int e * real_of_int d) * real_of_int e = inverse (real_of_int d)"
    using ep by (simp add: inverse_scale_left del: inverse_mult_distrib)
  show ?case using ep d head scale tail
    by (simp add: p scaled_decode_def smul_Cons map_int_scale smul_smul_eq
      mult_pos_pos del: inverse_mult_distrib)
qed

end
