theory Scaled_Fence
  imports Sign_Witness Spong_Uphill.Checker
begin

text \<open>
  Each polynomial carries a single positive denominator. Clearing denominators
  in the inputs lets the executable fence checker use integer arithmetic for
  composition, differentiation, and comparison with the witness.
\<close>

type_synonym scaled_poly = "int \<times> int list"

definition int_scale :: "int \<Rightarrow> int list \<Rightarrow> int list" where
  "int_scale k = map (\<lambda>x. k * x)"

lemma int_scale_ev [simp]:
  "pev (map real_of_int (int_scale k p)) t = real_of_int k * pev (map real_of_int p) t"
  by (induction p) (simp_all add: int_scale_def algebra_simps)

fun int_mul :: "int list \<Rightarrow> int list \<Rightarrow> int list" where
  "int_mul [] q = []"
| "int_mul p [] = []"
| "int_mul (c # p) q = int_add (int_scale c q) (0 # int_mul p q)"

lemma int_mul_ev [simp]:
  "pev (map real_of_int (int_mul p q)) t = pev (map real_of_int p) t * pev (map real_of_int q) t"
  by (induction p q rule: int_mul.induct) (simp_all add: algebra_simps)

fun int_derivative :: "int list \<Rightarrow> int list" where
  "int_derivative [] = []"
| "int_derivative (c # p) = int_add p (0 # int_derivative p)"

lemma int_derivative_real [simp]:
  "map real_of_int (int_derivative p) = pder (map real_of_int p)"
  by (induction p) simp_all

lemma smul_padd:
  "smul k (padd p q) = padd (smul k p) (smul k q)"
  by (induction p q rule: padd.induct) (simp_all add: smul_def algebra_simps)

lemma pder_smul: "pder (smul k p) = smul k (pder p)"
proof (induction p)
  case Nil
  then show ?case by (simp add: smul_def)
next
  case (Cons c p)
  have cons: "smul k (x # xs) = k * x # smul k xs" for x xs
    by (simp add: smul_def)
  show ?case using Cons.IH by (simp add: cons smul_padd)
qed

definition scaled_decode :: "scaled_poly \<Rightarrow> real list" where
  "scaled_decode p = smul (inverse (real_of_int (fst p))) (map real_of_int (snd p))"

abbreviation scaled_ev :: "scaled_poly \<Rightarrow> real \<Rightarrow> real" where
  "scaled_ev p t \<equiv> pev (scaled_decode p) t"

lemma scaled_eval:
  "scaled_ev p t = pev (map real_of_int (snd p)) t / real_of_int (fst p)"
  by (simp add: scaled_decode_def divide_inverse mult.commute)

definition scaled_add :: "scaled_poly \<Rightarrow> scaled_poly \<Rightarrow> scaled_poly" where
  "scaled_add p q =
    (fst p * fst q, int_add (int_scale (fst q) (snd p)) (int_scale (fst p) (snd q)))"

definition scaled_times :: "int \<Rightarrow> scaled_poly \<Rightarrow> scaled_poly" where
  "scaled_times k p = (fst p, int_scale k (snd p))"

definition scaled_mul :: "scaled_poly \<Rightarrow> scaled_poly \<Rightarrow> scaled_poly" where
  "scaled_mul p q = (fst p * fst q, int_mul (snd p) (snd q))"

definition scaled_derivative :: "scaled_poly \<Rightarrow> scaled_poly" where
  "scaled_derivative p = (fst p, int_derivative (snd p))"

lemma scaled_den [simp]:
  "fst (scaled_add p q) = fst p * fst q"
  "fst (scaled_times k p) = fst p"
  "fst (scaled_mul p q) = fst p * fst q"
  "fst (scaled_derivative p) = fst p"
  by (simp_all add: scaled_add_def scaled_times_def scaled_mul_def scaled_derivative_def)

lemma scaled_add_ev [simp]:
  "fst p \<noteq> 0 \<Longrightarrow> fst q \<noteq> 0 \<Longrightarrow>
    scaled_ev (scaled_add p q) t = scaled_ev p t + scaled_ev q t"
  by (simp add: scaled_eval scaled_add_def divide_simps algebra_simps)

lemma scaled_times_ev [simp]:
  "scaled_ev (scaled_times k p) t = real_of_int k * scaled_ev p t"
  by (simp add: scaled_eval scaled_times_def)

lemma scaled_mul_ev [simp]:
  "scaled_ev (scaled_mul p q) t = scaled_ev p t * scaled_ev q t"
  by (simp add: scaled_eval scaled_mul_def)

lemma scaled_derivative_decode [simp]:
  "scaled_decode (scaled_derivative p) = pder (scaled_decode p)"
  by (simp add: scaled_decode_def scaled_derivative_def pder_smul)

fun scaled_horner :: "int list \<Rightarrow> scaled_poly \<Rightarrow> scaled_poly" where
  "scaled_horner [] q = (1, [])"
| "scaled_horner (c # cs) q =
    scaled_add (1, [c]) (scaled_mul q (scaled_horner cs q))"

lemma scaled_horner_den [simp]:
  "fst (scaled_horner cs q) = fst q ^ length cs"
  by (induction cs) simp_all

lemma scaled_horner_ev:
  "fst q \<noteq> 0 \<Longrightarrow> scaled_ev (scaled_horner cs q) t =
    pev (map real_of_int cs) (scaled_ev q t)"
  by (induction cs) (simp_all add: scaled_eval[of "(1, [])"] scaled_eval[of "(1, [_])"])

definition scaled_comp :: "scaled_poly \<Rightarrow> scaled_poly \<Rightarrow> scaled_poly" where
  "scaled_comp p q =
    (let h = scaled_horner (snd p) q in (fst p * fst h, snd h))"

lemma scaled_comp_den [simp]:
  "fst (scaled_comp p q) = fst p * fst q ^ length (snd p)"
  by (simp add: scaled_comp_def Let_def)

lemma scaled_comp_ev [simp]:
  assumes "fst q \<noteq> 0"
  shows "scaled_ev (scaled_comp p q) t = scaled_ev p (scaled_ev q t)"
proof -
  let ?h = "scaled_horner (snd p) q"
  have "scaled_ev (scaled_comp p q) t = scaled_ev ?h t / real_of_int (fst p)"
    by (simp add: scaled_comp_def scaled_eval Let_def)
  then show ?thesis by (simp add: scaled_horner_ev[OF assms] scaled_eval[of p])
qed

definition scaled_cross :: "scaled_poly \<Rightarrow> scaled_poly \<Rightarrow> scaled_poly \<Rightarrow> scaled_poly
    \<Rightarrow> scaled_poly" where
  "scaled_cross A B u v =
    (let fa = scaled_times 2 (scaled_add (scaled_comp B v)
        (scaled_times (-1) (scaled_mul u (scaled_comp A v))));
      fb = scaled_add (scaled_times 2 (scaled_mul u (scaled_comp (scaled_derivative B) v)))
        (scaled_times (-1) (scaled_mul (scaled_mul u u) (scaled_comp (scaled_derivative A) v)))
    in scaled_add (scaled_mul (scaled_derivative u) fb)
        (scaled_times (-1) (scaled_mul (scaled_derivative v) fa)))"

lemma scaled_cross_ev:
  "fst A \<noteq> 0 \<Longrightarrow> fst B \<noteq> 0 \<Longrightarrow> fst u \<noteq> 0 \<Longrightarrow> fst v \<noteq> 0
    \<Longrightarrow> scaled_ev (scaled_cross A B u v) t =
      pev (crs_p (scaled_decode A) (scaled_decode B) (scaled_decode u) (scaled_decode v)) t"
  by (simp add: scaled_cross_def Let_def crs_p_def fa_p_def fb_p_def algebra_simps)

definition scaled_witness_binding :: "scaled_poly \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "scaled_witness_binding p d cs =
    (0 < fst p \<and> 0 < d \<and>
      list_all ((=) 0) (int_add (int_scale d (snd p)) (int_scale (- fst p) cs)))"

lemma zero_int_poly_ev: "list_all ((=) 0) cs \<Longrightarrow> pev (map real_of_int cs) t = 0"
  by (induction cs) simp_all

lemma scaled_witness_binding_ev:
  assumes "scaled_witness_binding p d cs"
  shows "scaled_ev p t = pev (map real_of_int cs) t / real_of_int d"
proof -
  have positive: "0 < fst p" "0 < d"
    using assms by (simp_all add: scaled_witness_binding_def)
  have zero: "pev (map real_of_int (int_add (int_scale d (snd p)) (int_scale (- fst p) cs))) t = 0"
    by (rule zero_int_poly_ev) (use assms in \<open>simp add: scaled_witness_binding_def\<close>)
  have "real_of_int d * pev (map real_of_int (snd p)) t = real_of_int (fst p) * pev (map real_of_int cs) t"
    using zero by simp
  with positive show ?thesis by (simp add: scaled_eval frac_eq_eq mult.commute)
qed

definition cross_witness_binding where
  "cross_witness_binding A B u v k d cs =
    (0 < fst A \<and> 0 < fst B \<and> 0 < fst u \<and> 0 < fst v \<and>
      scaled_witness_binding (scaled_times k (scaled_cross A B u v)) d cs)"

theorem cross_witness_sound:
  assumes "cross_witness_binding A B u v k d cs" "sign_replay cs w" "0 \<le> t" "t \<le> 1"
  shows "0 < pev (smul (real_of_int k)
    (crs_p (scaled_decode A) (scaled_decode B) (scaled_decode u) (scaled_decode v))) t"
proof -
  let ?p = "scaled_times k (scaled_cross A B u v)"
  have binding: "scaled_witness_binding ?p d cs" and
    nonzero: "fst A \<noteq> 0" "fst B \<noteq> 0" "fst u \<noteq> 0" "fst v \<noteq> 0"
    using assms(1) by (auto simp: cross_witness_binding_def)
  have "0 < scaled_ev ?p t"
    using scaled_witness_binding_ev[OF binding, of t] sign_replay_sound[OF assms(2-4)] binding
    by (simp add: scaled_witness_binding_def)
  then show ?thesis using scaled_cross_ev[OF nonzero, of t] by simp
qed

end
