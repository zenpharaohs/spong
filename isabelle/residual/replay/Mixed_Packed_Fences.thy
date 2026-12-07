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

datatype ms_wall = MS_Explicit scaled_poly | MS_Scale int

text \<open>Reconstruct a compact witness at its proposed scale. Exact coefficient
  equality checks the integer divisions before the original positivity test.\<close>

fun ms_wall_positive where
  "ms_wall_positive P (MS_Explicit W) = ms_exact_positive P W"
| "ms_wall_positive P (MS_Scale d) =
    (0 < d \<and> d dvd fst P \<and>
      (let factor = fst P div d in
        ms_exact_positive P (d, map (\<lambda>c. c div factor) (snd P))))"

lemma ms_wall_positive_sound:
  "ms_wall_positive P W \<Longrightarrow> pos01 8 (scaled_decode P)"
  by (cases W) (auto simp: Let_def intro: ms_exact_positive_sound)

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
     ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)))))))))"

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
     ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W))))))))"
    by (simp add: ms_side_ok_def a)
  from c0 obtain U where e1: "scaled_encode u = Some U"
    and c1: "(case scaled_encode v of None \<Rightarrow> False | Some V \<Rightarrow> (case scaled_encode [mx_ax C] of None \<Rightarrow> False | Some xo \<Rightarrow> (case scaled_encode [mx_bx C] of None \<Rightarrow> False | Some yo \<Rightarrow> (case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow> (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)))))))" by (cases "scaled_encode u") simp_all
  from c1 obtain V where e2: "scaled_encode v = Some V"
    and c2: "(case scaled_encode [mx_ax C] of None \<Rightarrow> False | Some xo \<Rightarrow> (case scaled_encode [mx_bx C] of None \<Rightarrow> False | Some yo \<Rightarrow> (case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow> (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W))))))" by (cases "scaled_encode v") simp_all
  from c2 obtain xo where e3: "scaled_encode [mx_ax C] = Some xo"
    and c3: "(case scaled_encode [mx_bx C] of None \<Rightarrow> False | Some yo \<Rightarrow> (case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow> (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)))))" by (cases "scaled_encode [mx_ax C]") simp_all
  from c3 obtain yo where e4: "scaled_encode [mx_bx C] = Some yo"
    and c4: "(case scaled_encode [mx_by C] of None \<Rightarrow> False | Some xi \<Rightarrow> (case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W))))" by (cases "scaled_encode [mx_bx C]") simp_all
  from c4 obtain xi where e5: "scaled_encode [mx_by C] = Some xi"
    and c5: "(case scaled_encode [mx_ay C] of None \<Rightarrow> False | Some yi \<Rightarrow> (case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)))" by (cases "scaled_encode [mx_by C]") simp_all
  from c5 obtain yi where e6: "scaled_encode [mx_ay C] = Some yi"
    and c6: "(case scaled_encode [h] of None \<Rightarrow> False | Some H \<Rightarrow> (case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W))" by (cases "scaled_encode [mx_ay C]") simp_all
  from c6 obtain H where e7: "scaled_encode [h] = Some H"
    and c7: "(case scaled_encode p of None \<Rightarrow> False | Some G \<Rightarrow> ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W)" by (cases "scaled_encode [h]") simp_all
  from c7 obtain G where e8: "scaled_encode p = Some G"
    and check: "ms_wall_positive (scaled_times k (ms_side_scaled A B U V xo yo xi yi H G)) W" by (cases "scaled_encode p") simp_all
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
  from ms_wall_positive_sound[OF check] show ?thesis by (simp add: dec)
qed

datatype ms_cell = MS_Cell ms_wall ms_wall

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

section \<open>Exact integer-scaled travel boxes\<close>

text \<open>On each box, reuse the four field polynomials composed with the
  physical b interval. Evaluate the three travel signs at positive integer
  scales. The executable equation preserves the original polynomials and
  depth-eight positivity tests.\<close>

definition mt_add :: "scaled_poly \<Rightarrow> scaled_poly \<Rightarrow> scaled_poly" where
  "mt_add p q =
    (if fst p = fst q then (fst p, int_add (snd p) (snd q)) else scaled_add p q)"

lemma mt_add_pos:
  "ms_pos p \<Longrightarrow> ms_pos q \<Longrightarrow> ms_pos (mt_add p q)"
  by (simp add: mt_add_def mult_pos_pos)

lemma mt_add_decode:
  assumes "ms_pos p" "ms_pos q"
  shows "scaled_decode (mt_add p q) = padd (scaled_decode p) (scaled_decode q)"
proof (cases "fst p = fst q")
  case True
  then show ?thesis by (simp add: mt_add_def scaled_decode_def smul_padd)
next
  case False
  then show ?thesis using assms by (simp add: mt_add_def)
qed

definition mt_half :: "scaled_poly \<Rightarrow> scaled_poly" where
  "mt_half p = (2 * fst p, snd p)"

lemma mt_half_pos: "ms_pos p \<Longrightarrow> ms_pos (mt_half p)"
  by (simp add: mt_half_def)

lemma mt_half_decode: "scaled_decode (mt_half p) = smul (1/2) (scaled_decode p)"
  by (simp add: mt_half_def scaled_decode_def smul_smul_eq inverse_mult_distrib)

definition mt_rate where
  "mt_rate A B DA DB i j u =
    ms_form i j
      (ms_sub (scaled_times 2 B) (scaled_times 2 (scaled_mul u A)),
       ms_sub (scaled_times 2 (scaled_mul u DB)) (scaled_mul (scaled_mul u u) DA))"

lemma mt_rate_field:
  "mt_rate (scaled_comp A v) (scaled_comp B v)
    (scaled_comp (scaled_derivative A) v) (scaled_comp (scaled_derivative B) v) i j u =
      ms_form i j (ms_field A B u v)"
  by (simp add: mt_rate_def ms_field_def)

definition mt_box_polys where
  "mt_box_polys A B i j v d l u m =
    (let rate = mt_rate (scaled_comp A v) (scaled_comp B v)
                 (scaled_comp (scaled_derivative A) v) (scaled_comp (scaled_derivative B) v) i j;
         P = rate (d,[l]); Q = rate (d,[u]); M = rate (d,[m])
     in (P,Q,mt_half (mt_add (scaled_times 4 M) (scaled_times (-1) (mt_add P Q)))))"

lemma mt_middle:
  assumes "ms_pos P" "ms_pos Q" "ms_pos M"
  shows "ms_pos (mt_half (mt_add (scaled_times 4 M) (scaled_times (-1) (mt_add P Q))))"
    and "scaled_decode (mt_half (mt_add (scaled_times 4 M) (scaled_times (-1) (mt_add P Q)))) =
      psub (smul 2 (scaled_decode M)) (smul (1/2) (padd (scaled_decode P) (scaled_decode Q)))"
  using assms by (simp_all add: mt_add_pos mt_half_pos mt_add_decode mt_half_decode
    psub_def smul_padd smul_smul_eq)

lemma mt_box_fast_eq:
  assumes a: "scaled_encode A = Some AA" and b: "scaled_encode B = Some BB"
    and i: "scaled_encode [mx_ax C] = Some I" and j: "scaled_encode [mx_bx C] = Some J"
    and v: "scaled_encode [s,t-s] = Some V"
    and limits: "scaled_encode [l,u,(l+u)/2] = Some (d,[L,U,M])"
  shows "(case mt_box_polys AA BB I J V d L U M of (P,Q,K) \<Rightarrow>
      t \<ge> s \<and> integer_pos01 8 P \<and> integer_pos01 8 Q \<and> integer_pos01 8 K)
    = mx_box_ok A B C l u s t"
proof -
  note D = scaled_encode_sound[OF a] scaled_encode_sound[OF b] scaled_encode_sound[OF i]
    scaled_encode_sound[OF j] scaled_encode_sound[OF v] scaled_encode_sound[OF limits]
  have d: "d > 0" using D(6) by simp
  have lim_dec: "scaled_decode (d,[L]) = [l]" "scaled_decode (d,[U]) = [u]"
    "scaled_decode (d,[M]) = [(l+u)/2]"
    using D(6) by (simp_all add: scaled_decode_def smul_def)
  have rate: "ms_pos (ms_form I J (ms_field AA BB (d,[x]) V))"
    "scaled_decode (ms_form I J (ms_field AA BB (d,[x]) V)) = mx_rate A B C [y] [s,t-s]"
    if y: "scaled_decode (d,[x]) = [y]" for x y
  proof -
    from D d have f: "ms_pos (fst (ms_field AA BB (d,[x]) V))"
      "ms_pos (snd (ms_field AA BB (d,[x]) V))"
      by (intro ms_field; force)+
    with D have F: "ms_pos (ms_form I J (ms_field AA BB (d,[x]) V))"
      "scaled_decode (ms_form I J (ms_field AA BB (d,[x]) V)) =
        padd (smul (mx_ax C) (scaled_decode (fst (ms_field AA BB (d,[x]) V))))
          (smul (mx_bx C) (scaled_decode (snd (ms_field AA BB (d,[x]) V))))"
      by (intro ms_form; force)+
    have E: "scaled_decode (fst (ms_field AA BB (d,[x]) V)) = fa_p A B [y] [s,t-s]"
      "scaled_decode (snd (ms_field AA BB (d,[x]) V)) = fb_p A B [y] [s,t-s]"
      using D d y by (subst ms_field; force)+
    from F E show
      "ms_pos (ms_form I J (ms_field AA BB (d,[x]) V))"
      "scaled_decode (ms_form I J (ms_field AA BB (d,[x]) V)) = mx_rate A B C [y] [s,t-s]"
      by (simp_all add: mx_rate_def mx_form_def)
  qed
  note P = rate[OF lim_dec(1)] and Q = rate[OF lim_dec(2)] and M = rate[OF lim_dec(3)]
  note K = mt_middle[OF P(1) Q(1) M(1)]
  show ?thesis by (simp add: mt_box_polys_def Let_def mt_rate_field mx_box_ok_def
      integer_pos01_eq[OF P(1)] integer_pos01_eq[OF Q(1)] integer_pos01_eq[OF K(1)]
      P(2) Q(2) M(2) K(2))
qed

definition mt_box_reference where
  "mt_box_reference A B C l u b q =
    (let P = mx_rate A B C [l] [b,q - b];
         Q = mx_rate A B C [u] [b,q - b];
         M = mx_rate A B C [(l + u) / 2] [b,q - b]
     in b \<le> q \<and> pos01 8 P \<and> pos01 8 Q \<and>
        pos01 8 (psub (smul 2 M) (smul (1 / 2) (padd P Q))))"

declare [[code drop: mx_box_ok]]

lemma mt_box_code [code]:
  "mx_box_ok A B C l u b q =
    (case map scaled_encode [A,B,[mx_ax C],[mx_bx C],[b,q-b],[l,u,(l+u)/2]] of
      [Some AA,Some BB,Some I,Some J,Some V,Some (d,[L,U,M])] \<Rightarrow>
        (case mt_box_polys AA BB I J V d L U M of (P,Q,K) \<Rightarrow>
          b \<le> q \<and> integer_pos01 8 P \<and> integer_pos01 8 Q \<and> integer_pos01 8 K)
    | _ \<Rightarrow> mt_box_reference A B C l u b q)"
proof -
  have ref: "mt_box_reference A B C l u b q = mx_box_ok A B C l u b q"
    by (simp add: mt_box_reference_def mx_box_ok_def)
  show ?thesis
  proof (cases "scaled_encode A")
    case None
    then show ?thesis
      by (simp only: list.map option.case list.case ref)
  next
    case (Some AA)
    note e0 = Some
    show ?thesis
    proof (cases "scaled_encode B")
      case None
      then show ?thesis using e0
        by (simp only: list.map option.case list.case ref)
    next
      case (Some BB)
      note e1 = Some
      show ?thesis
      proof (cases "scaled_encode [mx_ax C]")
        case None
        then show ?thesis using e0 e1
          by (simp only: list.map option.case list.case ref)
      next
        case (Some I)
        note e2 = Some
        show ?thesis
        proof (cases "scaled_encode [mx_bx C]")
          case None
          then show ?thesis using e0 e1 e2
            by (simp only: list.map option.case list.case ref)
        next
          case (Some J)
          note e3 = Some
          show ?thesis
          proof (cases "scaled_encode [b,q-b]")
            case None
            then show ?thesis using e0 e1 e2 e3
              by (simp only: list.map option.case list.case ref)
          next
            case (Some V)
            note e4 = Some
            show ?thesis
            proof (cases "scaled_encode [l,u,(l+u)/2]")
              case None
              then show ?thesis using e0 e1 e2 e3 e4
                by (simp only: list.map option.case list.case ref)
            next
              case (Some limits)
              note e5 = Some
              obtain d cs where limits: "limits = (d,cs)" by (cases limits) simp
              have dec: "scaled_decode (d,cs) = [l,u,(l+u)/2]"
                using scaled_encode_sound[OF e5] limits by simp
              have len: "length cs = 3"
                using arg_cong[OF dec, of length] by (simp add: scaled_decode_def smul_def)
              from len obtain L U M where cs: "cs = [L,U,M]"
                by (metis length_0_conv length_Suc_conv numeral_3_eq_3)
              from e5 have E: "scaled_encode [l,u,(l+u)/2] = Some (d,[L,U,M])"
                by (simp only: limits cs)
              show ?thesis
                using mt_box_fast_eq[OF e0 e1 e2 e3 e4 E, symmetric]
                by (simp only: e0 e1 e2 e3 e4 E list.map option.case list.case prod.case)
            qed
          qed
        qed
      qed
    qed
  qed
qed

section \<open>Packed fence batches\<close>

text \<open>The packed values are ordinary HOL data. Each batch checks both wall identities,
  the fence geometry, travel cover, entrance and exact exit rung.\<close>

datatype pk_word = PK_End
  | PK_D0 pk_word | PK_D1 pk_word | PK_D2 pk_word | PK_D3 pk_word | PK_D4 pk_word | PK_D5 pk_word | PK_D6 pk_word | PK_D7 pk_word | PK_D8 pk_word | PK_D9 pk_word | PK_D10 pk_word | PK_D11 pk_word | PK_D12 pk_word | PK_D13 pk_word | PK_D14 pk_word | PK_D15 pk_word
  | PK_Append pk_word pk_word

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
| "pk_acc a (PK_Append xs ys) = pk_acc (pk_acc a xs) ys"

definition pk_signed where
  "pk_signed w = (let u = pk_acc 0 w in if even u then u div 2 else -(u div 2) - 1)"

definition pk_polynomial :: "pk_word \<times> pk_word list \<Rightarrow> scaled_poly" where
  "pk_polynomial p = (pk_signed (fst p), map pk_signed (snd p))"

datatype pk_cell = PK_Cell "pk_word \<times> pk_word list" "pk_word \<times> pk_word list"
  | PK_Scale_Cell pk_word pk_word

fun pk_cell_decode where
  "pk_cell_decode (PK_Cell L U) = MS_Cell (MS_Explicit (pk_polynomial L)) (MS_Explicit (pk_polynomial U))"
| "pk_cell_decode (PK_Scale_Cell L U) = MS_Cell (MS_Scale (pk_signed L)) (MS_Scale (pk_signed U))"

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
