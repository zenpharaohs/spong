theory Fast_Sign
  imports Integer_Sign
begin

text \<open>
  Use the integer sign test on executable rational inputs. The fallback
  preserves the original definition on arbitrary real inputs.
\<close>

fun pos01_reference :: "nat \<Rightarrow> real list \<Rightarrow> bool" where
  "pos01_reference 0 p = pos1 p"
| "pos01_reference (Suc d) p = (pos1 p \<or>
    (pos01_reference d (pcomp p [0,1/2]) \<and> pos01_reference d (pcomp p [1/2,1/2])))"

lemma pos01_reference_eq: "pos01_reference d p = pos01 d p"
  by (induction d arbitrary: p) simp_all

declare [[code drop: pos01]]

lemma pos01_integer_code [code]:
  "pos01 d p = (case scaled_encode p of
    None \<Rightarrow> pos01_reference d p
  | Some q \<Rightarrow> integer_pos01 d q)"
proof (cases "scaled_encode p")
  case None
  then show ?thesis by (simp add: pos01_reference_eq)
next
  case (Some q)
  from scaled_encode_sound[OF Some] have q: "0 < fst q" "scaled_decode q = p" by simp_all
  with Some integer_pos01_eq[OF q(1), of d] show ?thesis by simp
qed

definition cross_pos01 where
  "cross_pos01 d A B u v k = (case (scaled_encode A, scaled_encode B, scaled_encode u, scaled_encode v) of
      (Some a, Some b, Some x, Some y) \<Rightarrow> integer_pos01 d (scaled_times k (scaled_cross a b x y))
    | _ \<Rightarrow> pos01 d (smul (real_of_int k) (crs_p A B u v)))"

lemma cross_pos01_eq:
  "cross_pos01 d A B u v k = pos01 d (smul (real_of_int k) (crs_p A B u v))"
proof -
  have accelerated: "integer_pos01 d (scaled_times k (scaled_cross a b x y)) =
      pos01 d (smul (real_of_int k) (crs_p A B u v))"
    if "scaled_encode A = Some a" "scaled_encode B = Some b"
      "scaled_encode u = Some x" "scaled_encode v = Some y" for a b x y
  proof -
    from scaled_encode_sound[OF that(1)] scaled_encode_sound[OF that(2)]
         scaled_encode_sound[OF that(3)] scaled_encode_sound[OF that(4)]
    have p: "0 < fst a" "0 < fst b" "0 < fst x" "0 < fst y"
      and dec: "scaled_decode a = A" "scaled_decode b = B" "scaled_decode x = u" "scaled_decode y = v"
      by simp_all
    have positive: "0 < fst (scaled_times k (scaled_cross a b x y))"
      using p by (simp add: scaled_cross_def Let_def mult_pos_pos)
    have nz: "fst a \<noteq> 0" "fst b \<noteq> 0" "fst x \<noteq> 0" "fst y \<noteq> 0"
      using p by auto
    show ?thesis by (simp add: integer_pos01_eq[OF positive] scaled_cross_decode[OF nz] dec)
  qed
  show ?thesis by (auto simp: cross_pos01_def accelerated split: option.splits)
qed

end
