theory Mixed_Packed_Fences
  imports Mixed_Replay Stable_Scaled_Fences
begin

section \<open>Exact integer-scaled wall checks\<close>

text \<open>The supplied wall polynomial has a positive integer scale. Check its coefficients
  against the exact field on the decoded arc before checking strict positivity.\<close>

abbreviation "ms_sub p q \<equiv> scaled_add p (scaled_times (-1) q)"
abbreviation "ms_pos p \<equiv> 0 < fst p"

definition ms_field where
  "ms_field A B u v =
    (ms_sub (scaled_times 2 (scaled_comp B v)) (scaled_times 2 (scaled_mul u (scaled_comp A v))),
     ms_sub (scaled_times 2 (scaled_mul u (scaled_comp (scaled_derivative B) v)))
       (scaled_mul (scaled_mul u u) (scaled_comp (scaled_derivative A) v)))"

lemma ms_field:
  assumes "ms_pos A" "ms_pos B" "ms_pos u" "ms_pos v"
  shows "ms_pos (fst (ms_field A B u v))" "ms_pos (snd (ms_field A B u v))"
    "scaled_decode (fst (ms_field A B u v)) =
      fa_p (scaled_decode A) (scaled_decode B) (scaled_decode u) (scaled_decode v)"
    "scaled_decode (snd (ms_field A B u v)) =
      fb_p (scaled_decode A) (scaled_decode B) (scaled_decode u) (scaled_decode v)"
  using assms by (simp_all add: ms_field_def fa_p_def fb_p_def psub_def mult_pos_pos)

definition ms_exact_positive where
  "ms_exact_positive P Q \<longleftrightarrow>
    ms_pos P \<and> ms_pos Q \<and>
    int_scale (fst Q) (snd P) = int_scale (fst P) (snd Q) \<and> integer_pos01 8 Q"

lemma ms_exact_positive_sound:
  assumes "ms_exact_positive P Q"
  shows "pos01 8 (scaled_decode P)"
proof -
  from assms have p: "ms_pos P" and q: "ms_pos Q"
    and bind: "int_scale (fst Q) (snd P) = int_scale (fst P) (snd Q)"
    and pos: "integer_pos01 8 Q" by (simp_all add: ms_exact_positive_def)
  from arg_cong[OF bind, of "map real_of_int"]
  have "smul (real_of_int (fst Q)) (map real_of_int (snd P)) =
      smul (real_of_int (fst P)) (map real_of_int (snd Q))"
    by (simp add: map_int_scale)
  from arg_cong[OF this, of "smul (inverse ((real_of_int (fst P)) * real_of_int (fst Q)))"]
  have "scaled_decode P = scaled_decode Q"
    using p q by (simp add: scaled_decode_def smul_smul_eq inverse_scale_left inverse_scale_right
      del: inverse_mult_distrib)
  with integer_pos01_eq[OF q, of 8] pos show ?thesis by simp
qed

lemma ms_single_mul: "pmul [x] ys = smul x ys"
  by (cases ys) (simp_all add: smul_Cons)

lemmas ms_encoded = scaled_encode_sound[THEN conjunct1] scaled_encode_sound[THEN conjunct2]

definition ms_form where
  "ms_form i j F = scaled_add (scaled_mul i (fst F)) (scaled_mul j (snd F))"

lemma ms_form:
  assumes "ms_pos i" "ms_pos j" "ms_pos (fst F)" "ms_pos (snd F)"
    "scaled_decode i = [x]" "scaled_decode j = [y]"
  shows "ms_pos (ms_form i j F)"
    "scaled_decode (ms_form i j F) =
      padd (smul x (scaled_decode (fst F))) (smul y (scaled_decode (snd F)))"
  using assms by (simp_all add: ms_form_def mult_pos_pos ms_single_mul)

definition ms_side_scaled where
  "ms_side_scaled A B u v xo yo xi yi h p =
    (let F = ms_field A B u v
     in ms_sub (scaled_mul h (ms_form yi xi F))
               (scaled_mul (scaled_derivative p) (ms_form xo yo F)))"

definition ms_side_ok where
  "ms_side_ok A B C x h p k W =
    (let (u,v) = mx_arc C [x,h] p in
     (case scaled_encode u of None \<Rightarrow> False | Some U \<Rightarrow>
     (case scaled_encode v of None \<Rightarrow> False | Some V \<Rightarrow>
     (case scaled_encode [mx_ax C] of None \<Rightarrow> False | Some xo \<Rightarrow>
     (case scaled_encode [mx_bx C] of None \<Rightarrow> False | Some yo \<Rightarrow>
     (case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow>
     (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow>
     (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow>
     (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow>
     ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)))))))))"

lemma ms_side_sound:
  assumes A: "ms_pos A" "ms_pos B" and ok: "ms_side_ok A B C x h p k W"
  shows "pos01 8 (smul (real_of_int k) (mx_side (scaled_decode A) (scaled_decode B) C x h p))"
proof -
  obtain u v where a: "mx_arc C [x,h] p = (u,v)" by (cases "mx_arc C [x,h] p") simp
  from ok have c0: "(case scaled_encode u of None \<Rightarrow> False | Some U \<Rightarrow>
     (case scaled_encode v of None \<Rightarrow> False | Some V \<Rightarrow>
     (case scaled_encode [mx_ax C] of None \<Rightarrow> False | Some xo \<Rightarrow>
     (case scaled_encode [mx_bx C] of None \<Rightarrow> False | Some yo \<Rightarrow>
     (case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow>
     (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow>
     (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow>
     (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow>
     ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W))))))))"
    by (simp add: ms_side_ok_def a)
  from c0 obtain U where e1: "scaled_encode u = Some U"
    and c1: "(case scaled_encode v of None \<Rightarrow> False | Some V \<Rightarrow> (case scaled_encode [mx_ax C] of None \<Rightarrow> False | Some xo \<Rightarrow> (case scaled_encode [mx_bx C] of None \<Rightarrow> False | Some yo \<Rightarrow> (case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow> (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)))))))" by (cases "scaled_encode u") simp_all
  from c1 obtain V where e2: "scaled_encode v = Some V"
    and c2: "(case scaled_encode [mx_ax C] of None \<Rightarrow> False | Some xo \<Rightarrow> (case scaled_encode [mx_bx C] of None \<Rightarrow> False | Some yo \<Rightarrow> (case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow> (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W))))))" by (cases "scaled_encode v") simp_all
  from c2 obtain xo where e3: "scaled_encode [mx_ax C] = Some xo"
    and c3: "(case scaled_encode [mx_bx C] of None \<Rightarrow> False | Some yo \<Rightarrow> (case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow> (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)))))" by (cases "scaled_encode [mx_ax C]") simp_all
  from c3 obtain yo where e4: "scaled_encode [mx_bx C] = Some yo"
    and c4: "(case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow> (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W))))" by (cases "scaled_encode [mx_bx C]") simp_all
  from c4 obtain xi where e5: "scaled_encode [mx_by C] = Some xi"
    and c5: "(case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)))" by (cases "scaled_encode [mx_by C]") simp_all
  from c5 obtain yi where e6: "scaled_encode [mx_ay C] = Some yi"
    and c6: "(case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W))" by (cases "scaled_encode [mx_ay C]") simp_all
  from c6 obtain H where e7: "scaled_encode [h] = Some H"
    and c7: "(case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)" by (cases "scaled_encode [h]") simp_all
  from c7 obtain G where e8: "scaled_encode p = Some G"
    and check: "ms_exact_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W" by (cases "scaled_encode p") simp_all
  note enc = e1 e2 e3 e4 e5 e6 e7 e8
  note E = ms_encoded[OF enc(1)] ms_encoded[OF enc(2)]
    ms_encoded[OF enc(3)] ms_encoded[OF enc(4)]
    ms_encoded[OF enc(5)] ms_encoded[OF enc(6)]
    ms_encoded[OF enc(7)] ms_encoded[OF enc(8)]
  note F = ms_field[OF A E(1,3)]
  note forms = ms_form[OF E(5,7) F(1,2) E(6,8)] ms_form[OF E(11,9) F(1,2) E(12,10)]
  have dec: "scaled_decode (ms_side_scaled A B U V xo yo xi yi H G) =
       mx_side (scaled_decode A) (scaled_decode B) C x h p"
    using E F forms by (simp add: ms_side_scaled_def mx_side_def mx_rate_def mx_form_def a Let_def
      psub_def mult_pos_pos ms_single_mul)
  from ms_exact_positive_sound[OF check] show ?thesis by (simp add: dec)
qed

datatype ms_cell = MS_Cell scaled_poly scaled_poly

fun ms_cell_ok where
  "ms_cell_ok A B R F (MS_Cell L U) =
    (let C = mx_chart F; x = mx_start F; h = mx_step F; l = mx_low F; u = mx_high F in
      0 < h \<and> mx_chart_ok C \<and> pos01 8 (psub u l) \<and> mx_enter F R \<and>
      mx_exit_low F \<le> pev l 1 \<and> pev u 1 \<le> mx_exit_high F \<and>
      ms_side_ok A B C x h l 1 L \<and> ms_side_ok A B C x h u (-1) U \<and>
      mx_travel_ok (scaled_decode A) (scaled_decode B) C x h l u (mx_cover F))"

lemma ms_cell_sound:
  assumes "ms_pos A" "ms_pos B" "ms_cell_ok A B R F W"
  shows "mx_cell_ok (scaled_decode A) (scaled_decode B) R F"
proof (cases W)
  case (MS_Cell L U)
  from assms(3) MS_Cell
  have lo: "ms_side_ok A B (mx_chart F) (mx_start F) (mx_step F) (mx_low F) 1 L"
    and hi: "ms_side_ok A B (mx_chart F) (mx_start F) (mx_step F) (mx_high F) (-1) U"
    by (simp_all add: Let_def)
  from ms_side_sound[OF assms(1,2) lo] ms_side_sound[OF assms(1,2) hi]
    assms(3) MS_Cell
  show ?thesis by (simp add: mx_cell_ok_def Let_def smul_def)
qed

fun ms_chain_ok where
  "ms_chain_ok A B R [] [] = True"
| "ms_chain_ok A B R (F#Fs) (W#Ws) =
    (ms_cell_ok A B R F W \<and> ms_chain_ok A B (mx_out F) Fs Ws)"
| "ms_chain_ok A B R Fs Ws = False"

lemma ms_chain_sound:
  assumes "ms_pos A" "ms_pos B" "ms_chain_ok A B R Fs Ws"
  shows "mx_chain_ok (scaled_decode A) (scaled_decode B) R Fs"
  using assms(3)
proof (induction Fs arbitrary: R Ws)
  case Nil
  then show ?case by simp
next
  case (Cons F Fs)
  from Cons.prems obtain W rest where c: "ms_cell_ok A B R F W"
    and t: "ms_chain_ok A B (mx_out F) Fs rest" by (cases Ws) auto
  from ms_cell_sound[OF assms(1,2) c] Cons.IH[OF t] show ?case by simp
qed

definition ms_batch_ok where
  "ms_batch_ok A B R Fs S Ws =
    (case (scaled_encode A, scaled_encode B) of
      (Some a, Some b) \<Rightarrow> ms_chain_ok a b R Fs Ws \<and> mx_chain_out R Fs = S
    | _ \<Rightarrow> False)"

lemma ms_batch_sound:
  assumes "ms_batch_ok A B R Fs S Ws"
  shows "mx_chain_batch_ok A B R Fs S"
proof -
  from assms obtain a b where enc: "scaled_encode A = Some a" "scaled_encode B = Some b"
    and ok: "ms_chain_ok a b R Fs Ws" and exit: "mx_chain_out R Fs = S"
    by (cases "scaled_encode A"; cases "scaled_encode B") (auto simp: ms_batch_ok_def)
  note A = ms_encoded[OF enc(1)] and B = ms_encoded[OF enc(2)]
  from ms_chain_sound[OF A(1) B(1) ok] A(2) B(2) exit show ?thesis
    by (simp add: mx_chain_batch_ok_def)
qed

section \<open>Packed fence batches\<close>

text \<open>The packed values are ordinary HOL data. Each batch checks both wall identities,
  the fence geometry, travel cover, entrance and exact exit rung.\<close>

datatype pk_word = PK_End
  | PK_D0 pk_word | PK_D1 pk_word | PK_D2 pk_word | PK_D3 pk_word | PK_D4 pk_word | PK_D5 pk_word | PK_D6 pk_word | PK_D7 pk_word | PK_D8 pk_word | PK_D9 pk_word | PK_D10 pk_word | PK_D11 pk_word | PK_D12 pk_word | PK_D13 pk_word | PK_D14 pk_word | PK_D15 pk_word

fun pk_acc :: "int \<Rightarrow> pk_word \<Rightarrow> int" where
  "pk_acc a PK_End = a"
| "pk_acc a (PK_D0 ds) = pk_acc (16 * a + 0) ds"
| "pk_acc a (PK_D1 ds) = pk_acc (16 * a + 1) ds"
| "pk_acc a (PK_D2 ds) = pk_acc (16 * a + 2) ds"
| "pk_acc a (PK_D3 ds) = pk_acc (16 * a + 3) ds"
| "pk_acc a (PK_D4 ds) = pk_acc (16 * a + 4) ds"
| "pk_acc a (PK_D5 ds) = pk_acc (16 * a + 5) ds"
| "pk_acc a (PK_D6 ds) = pk_acc (16 * a + 6) ds"
| "pk_acc a (PK_D7 ds) = pk_acc (16 * a + 7) ds"
| "pk_acc a (PK_D8 ds) = pk_acc (16 * a + 8) ds"
| "pk_acc a (PK_D9 ds) = pk_acc (16 * a + 9) ds"
| "pk_acc a (PK_D10 ds) = pk_acc (16 * a + 10) ds"
| "pk_acc a (PK_D11 ds) = pk_acc (16 * a + 11) ds"
| "pk_acc a (PK_D12 ds) = pk_acc (16 * a + 12) ds"
| "pk_acc a (PK_D13 ds) = pk_acc (16 * a + 13) ds"
| "pk_acc a (PK_D14 ds) = pk_acc (16 * a + 14) ds"
| "pk_acc a (PK_D15 ds) = pk_acc (16 * a + 15) ds"

definition pk_signed where
  "pk_signed w = (let u = pk_acc 0 w in if even u then u div 2 else -(u div 2) - 1)"

definition pk_polynomial :: "pk_word \<times> pk_word list \<Rightarrow> scaled_poly" where
  "pk_polynomial p = (pk_signed (fst p), map pk_signed (snd p))"

datatype pk_cell = PK_Cell "pk_word \<times> pk_word list" "pk_word \<times> pk_word list"

fun pk_cell_decode where
  "pk_cell_decode (PK_Cell L U) = MS_Cell (pk_polynomial L) (pk_polynomial U)"

datatype pg_rat = PG_Ratio pk_word pk_word | PG_Dyad pk_word pk_word

fun pg_rat_ok where
  "pg_rat_ok (PG_Ratio n d) = (0 < pk_signed d)"
| "pg_rat_ok (PG_Dyad n e) = (0 \<le> pk_signed e)"

fun pg_decode_rat where
  "pg_decode_rat (PG_Ratio n d) = real_of_int (pk_signed n) / real_of_int (pk_signed d)"
| "pg_decode_rat (PG_Dyad n e) =
    real_of_int (pk_signed n) / real_of_int (2 ^ nat (pk_signed e))"

datatype pg_chart = PG_A bool | PG_B bool | PG_Oblique pg_rat bool pg_rat pg_rat

definition pg_sign :: "bool \<Rightarrow> real" where
  "pg_sign forward = (if forward then 1 else -1)"

fun pg_chart_ok where
  "pg_chart_ok (PG_A d) = True"
| "pg_chart_ok (PG_B d) = True"
| "pg_chart_ok (PG_Oblique k d a b) = (pg_rat_ok k \<and> pg_rat_ok a \<and> pg_rat_ok b)"

fun pg_decode_chart where
  "pg_decode_chart (PG_A d) = MX_A (pg_sign d)"
| "pg_decode_chart (PG_B d) = MX_B (pg_sign d)"
| "pg_decode_chart (PG_Oblique k d a b) = MX_Oblique (pg_decode_rat k) (pg_sign d) (pg_decode_rat a) (pg_decode_rat b)"

datatype pg_fence = PG_Fence pg_chart pg_rat pg_rat "pg_rat list" "pg_rat list" mx_cover pg_rat pg_rat

fun pg_fence_ok where
  "pg_fence_ok (PG_Fence C x h lo hi T v w) =
    (pg_chart_ok C \<and> list_all pg_rat_ok (x # h # v # w # lo @ hi))"

fun pg_decode_fence where
  "pg_decode_fence (PG_Fence C x h lo hi T v w) =
    MX_Fence (pg_decode_chart C) (pg_decode_rat x) (pg_decode_rat h) (map pg_decode_rat lo) (map pg_decode_rat hi) T
      (pg_decode_rat v) (pg_decode_rat w)"

definition pg_fences where
  "pg_fences raw = map pg_decode_fence raw"

definition pg_batch_ok where
  "pg_batch_ok A B R G S Ws =
    (list_all pg_fence_ok G \<and> ms_batch_ok A B R (pg_fences G) S (map pk_cell_decode Ws))"

lemma pg_batch_sound:
  assumes "pg_batch_ok A B R G S Ws"
  shows "mx_chain_batch_ok A B R (pg_fences G) S"
  using assms unfolding pg_batch_ok_def by (blast intro: ms_batch_sound)

ML \<open>
structure Spong_Packed_Geometry =
struct
  val check = @{computation_check
      terms: Trueprop pg_batch_ok Rat.of_int Ratreal "0::rat" "1::rat" "0::int" "1::int"
        mx_real_int Code_Target_Int.positive Code_Target_Int.negative
        "uminus :: int \<Rightarrow> int"
        "uminus :: real \<Rightarrow> real" "divide :: real \<Rightarrow> real \<Rightarrow> real"
      datatypes: bool num integer mx_cover "real list" "real \<times> real" "point2 \<times> point2"
        pk_cell "pk_cell list" pk_word "pk_word list" "pk_word \<times> pk_word list"
        pg_rat "pg_rat list" pg_chart pg_fence "pg_fence list"};

  fun accepted ctxt ct =
    let val eq = check ctxt ct in
      if Thm.term_of (Thm.rhs_of eq) aconv \<^prop>\<open>True\<close>
      then Thm.equal_elim (Thm.symmetric eq) @{thm TrueI}
      else error "Packed geometry batch rejected"
    end
end
\<close>

ML_file "Mixed_Packed_Data.ML"

end
