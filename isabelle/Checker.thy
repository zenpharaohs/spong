(*  spong: a checker for the bands of fan cells, in one box or in a run of
    boxes, and its soundness.  The checker is executable on rational data;
    "True" is a proof.  *)

theory Checker
  imports Level Poly01
begin

text \<open>
  The instance-dependent half of a verified trace. The model is given by the
  coefficient lists of $A$ and $B$; a certificate is a list of bands, each with
  its two levels and one cubic arc of each wall, in one box (\<open>chain_ok\<close>) or
  with a box each (\<open>run_ok\<close>). The checker repeats every exact test on that
  data. Its soundness theorems turn the answer \<open>True\<close> into the statement of
  \<open>fan_band\<close>, band after band, and carry the orbit from one box into the
  next.
\<close>

section \<open>Certificates\<close>

datatype box = Box (alo: real) (ahi: real) (blo: real) (bhi: real)

datatype band = Band (top: real) (bot: real)
  (uh: "real list") (vh: "real list") (ul: "real list") (vl: "real list")

section \<open>The field and the loss along an arc\<close>

definition fa_p :: "real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list"
  where "fa_p pA pB u v = psub (smul 2 (pcomp pB v)) (smul 2 (pmul u (pcomp pA v)))"

definition fb_p :: "real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list"
  where "fb_p pA pB u v = psub (smul 2 (pmul u (pcomp (pder pB) v)))
    (pmul (pmul u u) (pcomp (pder pA) v))"

definition lev_p :: "real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list"
  where "lev_p C pA pB u v = padd [C] (psub (pmul (pmul u u) (pcomp pA v))
    (smul 2 (pmul u (pcomp pB v))))"

definition dot_p :: "real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list"
  where "dot_p pA pB u v = padd (pmul (pder u) (fa_p pA pB u v)) (pmul (pder v) (fb_p pA pB u v))"

definition crs_p :: "real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list"
  where "crs_p pA pB u v = psub (pmul (pder u) (fb_p pA pB u v)) (pmul (pder v) (fa_p pA pB u v))"

section \<open>The tests\<close>

text \<open>
  One sign of the travel component on the box. $F_a = 2(B - aA)$ is affine in
  $a$, and $F_b = a\,(2B' - aA')$ is $a$ times a function affine in $a$, so the
  sign at both ends of the $a$-interval, for all $b$ of the box, is enough.
\<close>

definition travel_ok :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> box \<Rightarrow> bool"
  where "travel_ok d pA pB la sg X = ((sg = 1 \<or> sg = - 1) \<and> alo X \<le> ahi X \<and>
    (if la then
       (0 < alo X
          \<and> pos_on d (smul sg (psub (smul 2 (pder pB)) (smul (alo X) (pder pA)))) (blo X) (bhi X)
          \<and> pos_on d (smul sg (psub (smul 2 (pder pB)) (smul (ahi X) (pder pA)))) (blo X) (bhi X))
       \<or> (ahi X < 0
          \<and> pos_on d (smul (- sg) (psub (smul 2 (pder pB)) (smul (alo X) (pder pA)))) (blo X) (bhi X)
          \<and> pos_on d (smul (- sg) (psub (smul 2 (pder pB)) (smul (ahi X) (pder pA)))) (blo X) (bhi X))
     else
       pos_on d (smul sg (psub pB (smul (alo X) pA))) (blo X) (bhi X)
       \<and> pos_on d (smul sg (psub pB (smul (ahi X) pA))) (blo X) (bhi X)))"

text \<open>The loss above \<open>ct\<close> on the edge the flow enters by and below \<open>cb\<close> on the other.\<close>

definition edges_ok ::
    "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> box \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "edges_ok d pA pB C la sg X ct cb =
    (if la then
       (let q_in = (if sg = 1 then blo X else bhi X); q_out = (if sg = 1 then bhi X else blo X) in
          pos_on d [C - ct, - 2 * pev pB q_in, pev pA q_in] (alo X) (ahi X)
          \<and> neg_on d [C - cb, - 2 * pev pB q_out, pev pA q_out] (alo X) (ahi X))
     else
       (let p_in = (if sg = 1 then alo X else ahi X); p_out = (if sg = 1 then ahi X else alo X) in
          pos_on d (padd [C - ct] (psub (smul (p_in * p_in) pA) (smul (2 * p_in) pB))) (blo X) (bhi X)
          \<and> neg_on d (padd [C - cb] (psub (smul (p_out * p_out) pA) (smul (2 * p_out) pB)))
              (blo X) (bhi X)))"

definition arc_in :: "nat \<Rightarrow> box \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool"
  where "arc_in d X u v = (pos_on d (psub u [alo X]) 0 1 \<and> pos_on d (psub [ahi X] u) 0 1
    \<and> pos_on d (psub v [blo X]) 0 1 \<and> pos_on d (psub [bhi X] v) 0 1)"

definition band_ok ::
    "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> box \<Rightarrow> band \<Rightarrow> bool"
  where "band_ok d pA pB C la sg X B = (bot B \<le> top B
    \<and> travel_ok d pA pB la sg X \<and> edges_ok d pA pB C la sg X (top B) (bot B)
    \<and> arc_in d X (uh B) (vh B) \<and> arc_in d X (ul B) (vl B)
    \<and> pos_on d (dot_p pA pB (uh B) (vh B)) 0 1 \<and> pos_on d (dot_p pA pB (ul B) (vl B)) 0 1
    \<and> pos_on d (smul (sg * (if la then 1 else - 1)) (crs_p pA pB (uh B) (vh B))) 0 1
    \<and> neg_on d (smul (sg * (if la then 1 else - 1)) (crs_p pA pB (ul B) (vl B))) 0 1
    \<and> top B \<le> pev (lev_p C pA pB (uh B) (vh B)) 0 \<and> pev (lev_p C pA pB (uh B) (vh B)) 1 \<le> bot B
    \<and> top B \<le> pev (lev_p C pA pB (ul B) (vl B)) 0 \<and> pev (lev_p C pA pB (ul B) (vl B)) 1 \<le> bot B)"

text \<open>
  Two bands in a row: the level between them is shared, and on each wall the
  arc is the same or the next one, which starts where the first ends, at that
  level.
\<close>

definition arc_link :: "real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow>
    real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> bool"
  where "arc_link C pA pB u v u' v' c = ((u' = u \<and> v' = v)
    \<or> (pev u 1 = pev u' 0 \<and> pev v 1 = pev v' 0
        \<and> pev (lev_p C pA pB u v) 1 = c \<and> pev (lev_p C pA pB u' v') 0 = c))"

definition band_link :: "real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> band \<Rightarrow> band \<Rightarrow> bool"
  where "band_link C pA pB B B' = (top B' = bot B
    \<and> arc_link C pA pB (uh B) (vh B) (uh B') (vh B') (bot B)
    \<and> arc_link C pA pB (ul B) (vl B) (ul B') (vl B') (bot B))"

fun chain_ok ::
    "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> box \<Rightarrow> band list \<Rightarrow> bool" where
  "chain_ok d pA pB C la sg X [] = False"
| "chain_ok d pA pB C la sg X [B] = band_ok d pA pB C la sg X B"
| "chain_ok d pA pB C la sg X (B # B' # Bs) = (band_ok d pA pB C la sg X B
    \<and> band_link C pA pB B B' \<and> chain_ok d pA pB C la sg X (B' # Bs))"

text \<open>
  A run: every band with its own box. Two boxes in a row have to overlap along
  the travel coordinate.
\<close>

definition box_link :: "bool \<Rightarrow> box \<Rightarrow> box \<Rightarrow> bool"
  where "box_link la X X' = (if la then blo X' \<le> bhi X \<and> blo X \<le> bhi X'
    else alo X' \<le> ahi X \<and> alo X \<le> ahi X')"

fun run_ok ::
    "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> (box \<times> band) list \<Rightarrow> bool" where
  "run_ok d pA pB C la sg [] = False"
| "run_ok d pA pB C la sg [(X, B)] = band_ok d pA pB C la sg X B"
| "run_ok d pA pB C la sg ((X, B) # (X', B') # r) = (band_ok d pA pB C la sg X B
    \<and> band_link C pA pB B B' \<and> box_link la X X' \<and> run_ok d pA pB C la sg ((X', B') # r))"

text \<open>
  A ladder: runs, each in its own chart. Where the travel coordinate changes,
  the other field component has to keep one sign on the last box of the run
  before; the walls keep their arcs but may exchange the names hi and lo.
\<close>

definition bflip :: "bool \<Rightarrow> band \<Rightarrow> band"
  where "bflip w B = (if w then Band (top B) (bot B) (ul B) (vl B) (uh B) (vh B) else B)"

datatype run = Run (rla: bool) (rsg: real) (rcs: "(box \<times> band) list")

definition flip_ok :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> run \<Rightarrow> run \<Rightarrow> bool"
  where "flip_ok d pA pB C r r' = (rla r' = (\<not> rla r)
    \<and> travel_ok d pA pB (rla r') (rsg r') (fst (last (rcs r)))
    \<and> band_link C pA pB (bflip (rsg r * rsg r' = 1) (snd (last (rcs r)))) (snd (hd (rcs r')))
    \<and> box_link (rla r') (fst (last (rcs r))) (fst (hd (rcs r'))))"

fun ladder_ok :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> run list \<Rightarrow> bool" where
  "ladder_ok d pA pB C [] = False"
| "ladder_ok d pA pB C [r] = run_ok d pA pB C (rla r) (rsg r) (rcs r)"
| "ladder_ok d pA pB C (r # r' # rs) = (run_ok d pA pB C (rla r) (rsg r) (rcs r)
    \<and> flip_ok d pA pB C r r' \<and> ladder_ok d pA pB C (r' # rs))"

section \<open>The same tests with less work\<close>

text \<open>
  The definitions above say what is tested. These equations, which the code
  generator uses in their place, say how: a level at a node is the loss at a
  point, the two field components along an arc are composed once for both of
  its tests, and an arc that also served the band before is not tested again.
\<close>

definition lev_at :: "real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
  where "lev_at C pA pB p q = C + (p * p * pev pA q - 2 * (p * pev pB q))"

lemma lev_pt: "pev (lev_p C pA pB u v) s = lev_at C pA pB (pev u s) (pev v s)"
  by (simp add: lev_p_def lev_at_def)

lemma arc_in_code [code]: "arc_in d X u v = (pos01 d (psub u [alo X]) \<and> pos01 d (psub [ahi X] u)
    \<and> pos01 d (psub v [blo X]) \<and> pos01 d (psub [bhi X] v))"
  by (simp add: arc_in_def pos_on_unit)

lemma arc_link_code [code]: "arc_link C pA pB u v u' v' c = ((u' = u \<and> v' = v)
    \<or> (pev u 1 = pev u' 0 \<and> pev v 1 = pev v' 0
        \<and> lev_at C pA pB (pev u 1) (pev v 1) = c \<and> lev_at C pA pB (pev u' 0) (pev v' 0) = c))"
  by (simp add: arc_link_def lev_pt)

definition arc_good :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool"
  where "arc_good d pA pB k u v = (pos_on d (dot_p pA pB u v) 0 1
    \<and> pos_on d (smul k (crs_p pA pB u v)) 0 1)"

lemma arc_good_code [code]: "arc_good d pA pB k u v =
    (let fa = fa_p pA pB u v; fb = fb_p pA pB u v; du = pder u; dv = pder v in
      pos01 d (padd (pmul du fa) (pmul dv fb)) \<and> pos01 d (smul k (psub (pmul du fb) (pmul dv fa))))"
  by (simp add: arc_good_def Let_def dot_p_def crs_p_def pos_on_unit)

definition rest_ok ::
    "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> box \<Rightarrow> band \<Rightarrow> bool"
  where "rest_ok d pA pB C la sg X B = (bot B \<le> top B
    \<and> travel_ok d pA pB la sg X \<and> edges_ok d pA pB C la sg X (top B) (bot B)
    \<and> arc_in d X (uh B) (vh B) \<and> arc_in d X (ul B) (vl B)
    \<and> top B \<le> lev_at C pA pB (pev (uh B) 0) (pev (vh B) 0)
    \<and> lev_at C pA pB (pev (uh B) 1) (pev (vh B) 1) \<le> bot B
    \<and> top B \<le> lev_at C pA pB (pev (ul B) 0) (pev (vl B) 0)
    \<and> lev_at C pA pB (pev (ul B) 1) (pev (vl B) 1) \<le> bot B)"

lemma band_ok_split [code]: "band_ok d pA pB C la sg X B = (rest_ok d pA pB C la sg X B
    \<and> arc_good d pA pB (sg * (if la then 1 else - 1)) (uh B) (vh B)
    \<and> arc_good d pA pB (- (sg * (if la then 1 else - 1))) (ul B) (vl B))"
  by (auto simp: band_ok_def rest_ok_def arc_good_def neg_on_def smul_smul lev_pt)

fun run_fast :: "nat \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> bool
    \<Rightarrow> (box \<times> band) list \<Rightarrow> bool" where
  "run_fast d pA pB C la sg gh gl [] = False"
| "run_fast d pA pB C la sg gh gl [(X, B)] = (rest_ok d pA pB C la sg X B
    \<and> (gh \<or> arc_good d pA pB (sg * (if la then 1 else - 1)) (uh B) (vh B))
    \<and> (gl \<or> arc_good d pA pB (- (sg * (if la then 1 else - 1))) (ul B) (vl B)))"
| "run_fast d pA pB C la sg gh gl ((X, B) # (X', B') # r) = (rest_ok d pA pB C la sg X B
    \<and> (gh \<or> arc_good d pA pB (sg * (if la then 1 else - 1)) (uh B) (vh B))
    \<and> (gl \<or> arc_good d pA pB (- (sg * (if la then 1 else - 1))) (ul B) (vl B))
    \<and> band_link C pA pB B B' \<and> box_link la X X'
    \<and> run_fast d pA pB C la sg (uh B' = uh B \<and> vh B' = vh B) (ul B' = ul B \<and> vl B' = vl B)
        ((X', B') # r))"

lemma run_fast_eq:
  assumes "gh \<Longrightarrow> arc_good d pA pB (sg * (if la then 1 else - 1))
      (uh (snd (hd cs))) (vh (snd (hd cs)))"
    and "gl \<Longrightarrow> arc_good d pA pB (- (sg * (if la then 1 else - 1)))
      (ul (snd (hd cs))) (vl (snd (hd cs)))"
  shows "run_fast d pA pB C la sg gh gl cs = run_ok d pA pB C la sg cs"
  using assms
proof (induction cs arbitrary: gh gl)
  case Nil
  show ?case by simp
next
  case (Cons c cs)
  note IH = Cons.IH and pr = Cons.prems
  obtain X B where c: "c = (X, B)" by (cases c)
  show ?case
  proof (cases cs)
    case Nil
    then show ?thesis using pr c by (auto simp: band_ok_split)
  next
    case (Cons c2 cs2)
    obtain X2 B2 where c2: "c2 = (X2, B2)" by (cases c2)
    show ?thesis
    proof (cases "band_ok d pA pB C la sg X B")
      case False
      then show ?thesis using pr c Cons c2 by (auto simp: band_ok_split)
    next
      case True
      then have g: "arc_good d pA pB (sg * (if la then 1 else - 1)) (uh B) (vh B)"
        "arc_good d pA pB (- (sg * (if la then 1 else - 1))) (ul B) (vl B)"
        by (simp_all add: band_ok_split)
      have "run_fast d pA pB C la sg (uh B2 = uh B \<and> vh B2 = vh B) (ul B2 = ul B \<and> vl B2 = vl B) cs
          = run_ok d pA pB C la sg cs"
        by (rule IH) (use g Cons c2 in auto)
      then show ?thesis using True c Cons c2 by (auto simp: band_ok_split)
    qed
  qed
qed

lemma run_ok_code [code]: "run_ok d pA pB C la sg cs = run_fast d pA pB C la sg False False cs"
  by (rule run_fast_eq[symmetric]) simp_all

text \<open>Two runs make one where the last band of the first links to the first of the second.\<close>

lemma run_ok_append:
  assumes "run_ok d pA pB C la sg cs" "run_ok d pA pB C la sg cs'"
    and "band_link C pA pB (snd (last cs)) (snd (hd cs'))"
    and "box_link la (fst (last cs)) (fst (hd cs'))"
  shows "run_ok d pA pB C la sg (cs @ cs')"
  using assms
proof (induction cs)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  note IH = Cons.IH and pr = Cons.prems
  obtain X B where c: "c = (X, B)" by (cases c)
  show ?case
  proof (cases cs)
    case Nil
    obtain X' B' r where cs': "cs' = (X', B') # r" using pr(2) by (cases cs') auto
    then show ?thesis using pr c Nil by simp
  next
    case (Cons c2 cs2)
    obtain X2 B2 where c2: "c2 = (X2, B2)" by (cases c2)
    have "run_ok d pA pB C la sg (cs @ cs')" by (rule IH) (use pr c Cons c2 in auto)
    then show ?thesis using pr c Cons c2 by simp
  qed
qed

section \<open>Soundness\<close>

lemma between_pos:
  fixes lo hi p u w :: real
  assumes "lo \<le> p" "p \<le> hi" "0 < u - lo * w" "0 < u - hi * w"
  shows "0 < u - p * w"
proof (cases "0 \<le> w")
  case True
  have "p * w \<le> hi * w" by (rule mult_right_mono[OF assms(2) True])
  then show ?thesis using assms(4) by linarith
next
  case False
  then have "w \<le> 0" by simp
  have "p * w \<le> lo * w" by (rule mult_right_mono_neg[OF assms(1) \<open>w \<le> 0\<close>])
  then show ?thesis using assms(3) by linarith
qed

locale model =
  fixes pA pB :: "real list" and C :: real

sublocale model \<subseteq> descent "pev pA" "pev pB" "pev (pder pA)" "pev (pder pB)" C
  by unfold_locales (rule pev_pder)+

context model
begin

lemma fa_ev [simp]: "pev (fa_p pA pB u v) s = Fa (pev u s) (pev v s)"
  by (simp add: fa_p_def Fa_def)

lemma fb_ev [simp]: "pev (fb_p pA pB u v) s = Fb (pev u s) (pev v s)"
  by (simp add: fb_p_def Fb_def power2_eq_square)

lemma lev_ev [simp]: "pev (lev_p C pA pB u v) s = L (pev u s) (pev v s)"
  by (simp add: lev_p_def L_def power2_eq_square)

lemma dot_ev: "pev (dot_p pA pB u v) s
    = pev (pder u) s * Fa (pev u s) (pev v s) + pev (pder v) s * Fb (pev u s) (pev v s)"
  by (simp add: dot_p_def)

lemma crs_ev: "pev (crs_p pA pB u v) s
    = pev (pder u) s * Fb (pev u s) (pev v s) - pev (pder v) s * Fa (pev u s) (pev v s)"
  by (simp add: crs_p_def)

lemma travel_sound:
  assumes ok: "travel_ok d pA pB la sg X"
    and b: "alo X \<le> p" "p \<le> ahi X" "blo X \<le> q" "q \<le> bhi X"
  shows "0 < sg * Ftrv la p q"
proof (cases la)
  case True
  let ?g = "\<lambda>r. 2 * pev (pder pB) q - r * pev (pder pA) q"
  from ok True consider
    (pos) "0 < alo X"
      "pos_on d (smul sg (psub (smul 2 (pder pB)) (smul (alo X) (pder pA)))) (blo X) (bhi X)"
      "pos_on d (smul sg (psub (smul 2 (pder pB)) (smul (ahi X) (pder pA)))) (blo X) (bhi X)"
    | (neg) "ahi X < 0"
      "pos_on d (smul (- sg) (psub (smul 2 (pder pB)) (smul (alo X) (pder pA)))) (blo X) (bhi X)"
      "pos_on d (smul (- sg) (psub (smul 2 (pder pB)) (smul (ahi X) (pder pA)))) (blo X) (bhi X)"
    by (auto simp: travel_ok_def)
  then show ?thesis
  proof cases
    case pos
    have e0: "0 < sg * (2 * pev (pder pB) q) - alo X * (sg * pev (pder pA) q)"
      using pos_on_sound[OF pos(2) b(3,4)] by (simp add: algebra_simps)
    have e1: "0 < sg * (2 * pev (pder pB) q) - ahi X * (sg * pev (pder pA) q)"
      using pos_on_sound[OF pos(3) b(3,4)] by (simp add: algebra_simps)
    have mid: "0 < sg * (2 * pev (pder pB) q) - p * (sg * pev (pder pA) q)"
      by (rule between_pos[OF b(1,2) e0 e1])
    have "0 < p" using pos(1) b(1) by simp
    then have "0 < p * (sg * (2 * pev (pder pB) q) - p * (sg * pev (pder pA) q))"
      using mid by (rule mult_pos_pos)
    then show ?thesis using True by (simp add: Ftrv_def Fb_def power2_eq_square algebra_simps)
  next
    case neg
    have e0: "0 < - sg * (2 * pev (pder pB) q) - alo X * (- sg * pev (pder pA) q)"
      using pos_on_sound[OF neg(2) b(3,4)] by (simp add: algebra_simps)
    have e1: "0 < - sg * (2 * pev (pder pB) q) - ahi X * (- sg * pev (pder pA) q)"
      using pos_on_sound[OF neg(3) b(3,4)] by (simp add: algebra_simps)
    have mid: "0 < - sg * (2 * pev (pder pB) q) - p * (- sg * pev (pder pA) q)"
      by (rule between_pos[OF b(1,2) e0 e1])
    have "0 < - p" using neg(1) b(2) by simp
    then have "0 < - p * (- sg * (2 * pev (pder pB) q) - p * (- sg * pev (pder pA) q))"
      using mid by (rule mult_pos_pos)
    then show ?thesis using True by (simp add: Ftrv_def Fb_def power2_eq_square algebra_simps)
  qed
next
  case False
  from ok False have
    k0: "pos_on d (smul sg (psub pB (smul (alo X) pA))) (blo X) (bhi X)"
    and k1: "pos_on d (smul sg (psub pB (smul (ahi X) pA))) (blo X) (bhi X)"
    by (simp_all add: travel_ok_def)
  have e0: "0 < sg * pev pB q - alo X * (sg * pev pA q)"
    using pos_on_sound[OF k0 b(3,4)] by (simp add: algebra_simps)
  have e1: "0 < sg * pev pB q - ahi X * (sg * pev pA q)"
    using pos_on_sound[OF k1 b(3,4)] by (simp add: algebra_simps)
  have "0 < sg * pev pB q - p * (sg * pev pA q)"
    by (rule between_pos[OF b(1,2) e0 e1])
  then show ?thesis using False by (simp add: Ftrv_def Fa_def algebra_simps)
qed

lemma edges_sound:
  assumes ok: "edges_ok d pA pB C la sg X ct cb"
    and b: "alo X \<le> p" "p \<le> ahi X" "blo X \<le> q" "q \<le> bhi X"
    and e: "if la then q = blo X \<or> q = bhi X else p = alo X \<or> p = ahi X"
  shows "L p q < cb \<or> ct < L p q"
proof (cases la)
  case True
  define q_in where "q_in = (if sg = 1 then blo X else bhi X)"
  define q_out where "q_out = (if sg = 1 then bhi X else blo X)"
  from ok True have
    P: "pos_on d [C - ct, - 2 * pev pB q_in, pev pA q_in] (alo X) (ahi X)"
    and N: "neg_on d [C - cb, - 2 * pev pB q_out, pev pA q_out] (alo X) (ahi X)"
    by (simp_all add: edges_ok_def Let_def q_in_def q_out_def)
  have hi: "ct < L p q_in"
    using pos_on_sound[OF P b(1,2)] by (simp add: L_def power2_eq_square algebra_simps)
  have lo: "L p q_out < cb"
    using neg_on_sound[OF N b(1,2)] by (simp add: L_def power2_eq_square algebra_simps)
  from e True have "q = q_in \<or> q = q_out" by (auto simp: q_in_def q_out_def)
  with hi lo show ?thesis by auto
next
  case False
  define p_in where "p_in = (if sg = 1 then alo X else ahi X)"
  define p_out where "p_out = (if sg = 1 then ahi X else alo X)"
  from ok False have
    P: "pos_on d (padd [C - ct] (psub (smul (p_in * p_in) pA) (smul (2 * p_in) pB))) (blo X) (bhi X)"
    and N: "neg_on d (padd [C - cb] (psub (smul (p_out * p_out) pA) (smul (2 * p_out) pB)))
        (blo X) (bhi X)"
    by (simp_all add: edges_ok_def Let_def p_in_def p_out_def)
  have hi: "ct < L p_in q"
    using pos_on_sound[OF P b(3,4)] by (simp add: L_def power2_eq_square algebra_simps)
  have lo: "L p_out q < cb"
    using neg_on_sound[OF N b(3,4)] by (simp add: L_def power2_eq_square algebra_simps)
  from e False have "p = p_in \<or> p = p_out" by (auto simp: p_in_def p_out_def)
  with hi lo show ?thesis by auto
qed

lemma arc_in_sound:
  assumes "arc_in d X u v" "0 \<le> s" "s \<le> 1"
  shows "alo X < pev u s \<and> pev u s < ahi X \<and> blo X < pev v s \<and> pev v s < bhi X"
proof -
  from assms(1) have c: "pos_on d (psub u [alo X]) 0 1" "pos_on d (psub [ahi X] u) 0 1"
    "pos_on d (psub v [blo X]) 0 1" "pos_on d (psub [bhi X] v) 0 1"
    by (simp_all add: arc_in_def)
  show ?thesis
    using pos_on_sound[OF c(1) assms(2,3)] pos_on_sound[OF c(2) assms(2,3)]
      pos_on_sound[OF c(3) assms(2,3)] pos_on_sound[OF c(4) assms(2,3)] by simp
qed


section \<open>One band, and the step from a band to the next\<close>

text \<open>
  The orbit's state with respect to a band: in the box, at a level of the
  band, and between the two arcs at that level.
\<close>

definition state :: "bool \<Rightarrow> box \<Rightarrow> band \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "state la X B p q \<longleftrightarrow> alo X \<le> p \<and> p \<le> ahi X \<and> blo X \<le> q \<and> q \<le> bhi X
    \<and> bot B \<le> L p q \<and> L p q \<le> top B
    \<and> (\<exists>sh sl. 0 \<le> sh \<and> sh \<le> 1 \<and> 0 \<le> sl \<and> sl \<le> 1
        \<and> L (pev (uh B) sh) (pev (vh B) sh) = L p q \<and> L (pev (ul B) sl) (pev (vl B) sl) = L p q
        \<and> lat la (pev (ul B) sl) (pev (vl B) sl) \<le> lat la p q
        \<and> lat la p q \<le> lat la (pev (uh B) sh) (pev (vh B) sh))"

lemma orbit_on_subset: "orbit_on S a b \<Longrightarrow> S' \<subseteq> S \<Longrightarrow> orbit_on S' a b"
  by (auto simp: orbit_on_def)

lemma band_step:
  assumes ok: "band_ok d pA pB C la sg X B"
    and orb: "orbit_on {t0..T} a b"
    and st: "state la X B (a t0) (b t0)"
    and bottom: "bot B \<le> L (a T) (b T)"
    and t: "t0 \<le> t" "t \<le> T"
  shows "state la X B (a t) (b t)"
proof -
  from ok have tr: "travel_ok d pA pB la sg X"
    and ed: "edges_ok d pA pB C la sg X (top B) (bot B)"
    and ah: "arc_in d X (uh B) (vh B)" and al: "arc_in d X (ul B) (vl B)"
    and dh: "pos_on d (dot_p pA pB (uh B) (vh B)) 0 1"
    and dl: "pos_on d (dot_p pA pB (ul B) (vl B)) 0 1"
    and ch: "pos_on d (smul (sg * (if la then 1 else - 1)) (crs_p pA pB (uh B) (vh B))) 0 1"
    and cl: "neg_on d (smul (sg * (if la then 1 else - 1)) (crs_p pA pB (ul B) (vl B))) 0 1"
    and cvh: "top B \<le> pev (lev_p C pA pB (uh B) (vh B)) 0"
      "pev (lev_p C pA pB (uh B) (vh B)) 1 \<le> bot B"
    and cvl: "top B \<le> pev (lev_p C pA pB (ul B) (vl B)) 0"
      "pev (lev_p C pA pB (ul B) (vl B)) 1 \<le> bot B"
    by (simp_all add: band_ok_def)
  from tr have sg: "sg = 1 \<or> sg = - 1" by (simp add: travel_ok_def)
  from st obtain sh0 sl0 where bx: "alo X \<le> a t0" "a t0 \<le> ahi X" "blo X \<le> b t0" "b t0 \<le> bhi X"
    and lv: "bot B \<le> L (a t0) (b t0)" "L (a t0) (b t0) \<le> top B"
    and h0: "0 \<le> sh0" "sh0 \<le> 1" "L (pev (uh B) sh0) (pev (vh B) sh0) = L (a t0) (b t0)"
      "lat la (a t0) (b t0) \<le> lat la (pev (uh B) sh0) (pev (vh B) sh0)"
    and l0: "0 \<le> sl0" "sl0 \<le> 1" "L (pev (ul B) sl0) (pev (vl B) sl0) = L (a t0) (b t0)"
      "lat la (pev (ul B) sl0) (pev (vl B) sl0) \<le> lat la (a t0) (b t0)"
    by (auto simp: state_def)
  have doth: "0 < pev (pder (uh B)) s * Fa (pev (uh B) s) (pev (vh B) s)
      + pev (pder (vh B)) s * Fb (pev (uh B) s) (pev (vh B) s)" if "0 \<le> s" "s \<le> 1" for s
    using pos_on_sound[OF dh that] by (simp add: dot_ev)
  have dotl: "0 < pev (pder (ul B)) s * Fa (pev (ul B) s) (pev (vl B) s)
      + pev (pder (vl B)) s * Fb (pev (ul B) s) (pev (vl B) s)" if "0 \<le> s" "s \<le> 1" for s
    using pos_on_sound[OF dl that] by (simp add: dot_ev)
  have conth: "isCont (\<lambda>s. pev (pder (uh B)) s * Fa (pev (uh B) s) (pev (vh B) s)
      + pev (pder (vh B)) s * Fb (pev (uh B) s) (pev (vh B) s)) x" for x
  proof -
    have "(\<lambda>s. pev (pder (uh B)) s * Fa (pev (uh B) s) (pev (vh B) s)
        + pev (pder (vh B)) s * Fb (pev (uh B) s) (pev (vh B) s)) = pev (dot_p pA pB (uh B) (vh B))"
      by (rule ext) (simp add: dot_ev)
    then show ?thesis by (simp add: pev_cont)
  qed
  have contl: "isCont (\<lambda>s. pev (pder (ul B)) s * Fa (pev (ul B) s) (pev (vl B) s)
      + pev (pder (vl B)) s * Fb (pev (ul B) s) (pev (vl B) s)) x" for x
  proof -
    have "(\<lambda>s. pev (pder (ul B)) s * Fa (pev (ul B) s) (pev (vl B) s)
        + pev (pder (vl B)) s * Fb (pev (ul B) s) (pev (vl B) s)) = pev (dot_p pA pB (ul B) (vl B))"
      by (rule ext) (simp add: dot_ev)
    then show ?thesis by (simp add: pev_cont)
  qed
  have crh: "0 < sg * (if la then 1 else - 1) * (pev (pder (uh B)) s * Fb (pev (uh B) s) (pev (vh B) s)
      - pev (pder (vh B)) s * Fa (pev (uh B) s) (pev (vh B) s))" if "0 \<le> s" "s \<le> 1" for s
    using pos_on_sound[OF ch that] by (simp add: crs_ev)
  have crl: "sg * (if la then 1 else - 1) * (pev (pder (ul B)) s * Fb (pev (ul B) s) (pev (vl B) s)
      - pev (pder (vl B)) s * Fa (pev (ul B) s) (pev (vl B) s)) < 0" if "0 \<le> s" "s \<le> 1" for s
    using neg_on_sound[OF cl that] by (simp add: crs_ev)
  have boxh: "alo X \<le> pev (uh B) s \<and> pev (uh B) s \<le> ahi X
      \<and> blo X \<le> pev (vh B) s \<and> pev (vh B) s \<le> bhi X" if "0 \<le> s" "s \<le> 1" for s
    using arc_in_sound[OF ah that] by simp
  have boxl: "alo X \<le> pev (ul B) s \<and> pev (ul B) s \<le> ahi X
      \<and> blo X \<le> pev (vl B) s \<and> pev (vl B) s \<le> bhi X" if "0 \<le> s" "s \<le> 1" for s
    using arc_in_sound[OF al that] by simp
  have strict_h: "lat la (pev (uh B) s) (pev (vh B) s) < lat la (ahi X) (bhi X)"
    if "0 \<le> s" "s \<le> 1" for s
    using arc_in_sound[OF ah that] by (simp add: lat_def)
  have strict_l: "lat la (alo X) (blo X) < lat la (pev (ul B) s) (pev (vl B) s)"
    if "0 \<le> s" "s \<le> 1" for s
    using arc_in_sound[OF al that] by (simp add: lat_def)
  have coverh: "top B \<le> L (pev (uh B) 0) (pev (vh B) 0)" "L (pev (uh B) 1) (pev (vh B) 1) \<le> bot B"
    using cvh by simp_all
  have coverl: "top B \<le> L (pev (ul B) 0) (pev (vl B) 0)" "L (pev (ul B) 1) (pev (vl B) 1) \<le> bot B"
    using cvl by simp_all
  have res: "\<exists>sh sl. 0 \<le> sh \<and> sh \<le> 1 \<and> 0 \<le> sl \<and> sl \<le> 1
      \<and> L (pev (uh B) sh) (pev (vh B) sh) = L (a t) (b t)
      \<and> L (pev (ul B) sl) (pev (vl B) sl) = L (a t) (b t)
      \<and> lat la (pev (ul B) sl) (pev (vl B) sl) \<le> lat la (a t) (b t)
      \<and> lat la (a t) (b t) \<le> lat la (pev (uh B) sh) (pev (vh B) sh)
      \<and> alo X < a t \<and> a t < ahi X \<and> blo X < b t \<and> b t < bhi X"
    by (rule fan_band[where la = la and sg = sg and ?c0.0 = "top B" and ?c1.0 = "bot B"
          and uh = "pev (uh B)" and vh = "pev (vh B)"
          and uh' = "pev (pder (uh B))" and vh' = "pev (pder (vh B))"
          and ul = "pev (ul B)" and vl = "pev (vl B)"
          and ul' = "pev (pder (ul B))" and vl' = "pev (pder (vl B))"
          and a_lo = "alo X" and a_hi = "ahi X" and b_lo = "blo X" and b_hi = "bhi X"
          and ?sh0.0 = sh0 and ?sl0.0 = sl0,
          OF orb sg travel_sound[OF tr] edges_sound[OF ed] pev_pder pev_pder pev_pder pev_pder
          boxh boxl strict_h strict_l doth dotl conth conth contl contl crh crl coverh coverl
          lv(2) bottom bx h0 l0 t])
  have "L (a t) (b t) \<le> L (a t0) (b t0)" by (rule loss_antimono[OF orb]) (use t in auto)
  moreover have "L (a T) (b T) \<le> L (a t) (b t)" by (rule loss_antimono[OF orb]) (use t in auto)
  ultimately show ?thesis unfolding state_def using res lv bottom by force
qed

text \<open>Along an arc with $p' \cdot F > 0$ the level determines the parameter.\<close>

lemma arc_level_inj:
  assumes dot: "pos_on d (dot_p pA pB u v) 0 1"
    and s: "0 \<le> s" "s \<le> 1" and r: "0 \<le> r" "r \<le> 1"
    and eq: "L (pev u s) (pev v s) = L (pev u r) (pev v r)"
  shows "s = r"
proof (rule ccontr)
  assume ne: "s \<noteq> r"
  have dec: "L (pev u y) (pev v y) < L (pev u x) (pev v x)" if "0 \<le> x" "x < y" "y \<le> 1" for x y
  proof (rule DERIV_neg_imp_decreasing[OF that(2)])
    fix z assume z: "x \<le> z" "z \<le> y"
    have pos: "0 < pev (pder u) z * Fa (pev u z) (pev v z) + pev (pder v) z * Fb (pev u z) (pev v z)"
      using pos_on_sound[OF dot, of z] z that by (simp add: dot_ev)
    have D: "((\<lambda>r. L (pev u r) (pev v r)) has_real_derivative
        - (pev (pder u) z * Fa (pev u z) (pev v z) + pev (pder v) z * Fb (pev u z) (pev v z))) (at z)"
      by (rule L_along[OF pev_pder pev_pder])
    show "\<exists>w. ((\<lambda>r. L (pev u r) (pev v r)) has_real_derivative w) (at z) \<and> w < 0"
      using D pos by (intro exI[of _ "- (pev (pder u) z * Fa (pev u z) (pev v z)
        + pev (pder v) z * Fb (pev u z) (pev v z))"] conjI) simp_all
  qed
  from ne consider "s < r" | "r < s" by linarith
  then show False using dec[of s r] dec[of r s] s r eq by cases auto
qed

lemma link_step0:
  assumes dh: "pos_on d (dot_p pA pB (uh B) (vh B)) 0 1"
    and dl: "pos_on d (dot_p pA pB (ul B) (vl B)) 0 1"
    and bt: "bot B' \<le> top B'"
    and lk: "band_link C pA pB B B'"
    and st: "state la X B p q" and lv: "L p q = bot B"
  shows "state la X B' p q"
proof -
  from lk have tb: "top B' = bot B"
    and kh: "arc_link C pA pB (uh B) (vh B) (uh B') (vh B') (bot B)"
    and kl: "arc_link C pA pB (ul B) (vl B) (ul B') (vl B') (bot B)"
    by (simp_all add: band_link_def)
  from st obtain sh sl where bx: "alo X \<le> p" "p \<le> ahi X" "blo X \<le> q" "q \<le> bhi X"
    and h: "0 \<le> sh" "sh \<le> 1" "L (pev (uh B) sh) (pev (vh B) sh) = L p q"
      "lat la p q \<le> lat la (pev (uh B) sh) (pev (vh B) sh)"
    and l: "0 \<le> sl" "sl \<le> 1" "L (pev (ul B) sl) (pev (vl B) sl) = L p q"
      "lat la (pev (ul B) sl) (pev (vl B) sl) \<le> lat la p q"
    by (auto simp: state_def)
  have H: "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> L (pev (uh B') s) (pev (vh B') s) = L p q
      \<and> lat la p q \<le> lat la (pev (uh B') s) (pev (vh B') s)"
  proof -
    from kh consider (same) "uh B' = uh B" "vh B' = vh B"
      | (node) "pev (uh B) 1 = pev (uh B') 0" "pev (vh B) 1 = pev (vh B') 0"
        "L (pev (uh B) 1) (pev (vh B) 1) = bot B" "L (pev (uh B') 0) (pev (vh B') 0) = bot B"
      by (auto simp: arc_link_def)
    then show ?thesis
    proof cases
      case same
      then show ?thesis using h by auto
    next
      case node
      have eq: "L (pev (uh B) sh) (pev (vh B) sh) = L (pev (uh B) 1) (pev (vh B) 1)"
        using h(3) lv node(3) by simp
      have "sh = 1" by (rule arc_level_inj[OF dh h(1,2) _ _ eq]) simp_all
      then have "lat la p q \<le> lat la (pev (uh B') 0) (pev (vh B') 0)" using h(4) node(1,2) by simp
      moreover have "L (pev (uh B') 0) (pev (vh B') 0) = L p q" using node(4) lv by simp
      ultimately show ?thesis by (intro exI[of _ 0]) simp
    qed
  qed
  have Lw: "\<exists>s. 0 \<le> s \<and> s \<le> 1 \<and> L (pev (ul B') s) (pev (vl B') s) = L p q
      \<and> lat la (pev (ul B') s) (pev (vl B') s) \<le> lat la p q"
  proof -
    from kl consider (same) "ul B' = ul B" "vl B' = vl B"
      | (node) "pev (ul B) 1 = pev (ul B') 0" "pev (vl B) 1 = pev (vl B') 0"
        "L (pev (ul B) 1) (pev (vl B) 1) = bot B" "L (pev (ul B') 0) (pev (vl B') 0) = bot B"
      by (auto simp: arc_link_def)
    then show ?thesis
    proof cases
      case same
      then show ?thesis using l by auto
    next
      case node
      have eq: "L (pev (ul B) sl) (pev (vl B) sl) = L (pev (ul B) 1) (pev (vl B) 1)"
        using l(3) lv node(3) by simp
      have "sl = 1" by (rule arc_level_inj[OF dl l(1,2) _ _ eq]) simp_all
      then have "lat la (pev (ul B') 0) (pev (vl B') 0) \<le> lat la p q" using l(4) node(1,2) by simp
      moreover have "L (pev (ul B') 0) (pev (vl B') 0) = L p q" using node(4) lv by simp
      ultimately show ?thesis by (intro exI[of _ 0]) simp
    qed
  qed
  from H Lw bx lv tb bt show ?thesis unfolding state_def by force
qed

lemma link_step:
  assumes ok: "band_ok d pA pB C la sg X B" and bt: "bot B' \<le> top B'"
    and lk: "band_link C pA pB B B'"
    and st: "state la X B p q" and lv: "L p q = bot B"
  shows "state la X B' p q"
proof -
  from ok have dh: "pos_on d (dot_p pA pB (uh B) (vh B)) 0 1"
    and dl: "pos_on d (dot_p pA pB (ul B) (vl B)) 0 1" by (simp_all add: band_ok_def)
  show ?thesis by (rule link_step0[OF dh dl bt lk st lv])
qed

section \<open>The chain\<close>

text \<open>
  If the checker accepts the chain, an orbit that is in the first band's state
  is, at every later time at which its level is still at or above the bottom of
  the last band, in the state of one of the bands.
\<close>

theorem chain_sound:
  assumes ok: "chain_ok d pA pB C la sg X Bs"
    and orb: "orbit_on {t0..T} a b"
    and st: "state la X (hd Bs) (a t0) (b t0)"
    and t: "t0 \<le> t" "t \<le> T"
    and lv: "bot (last Bs) \<le> L (a t) (b t)"
  shows "\<exists>B \<in> set Bs. state la X B (a t) (b t)"
  using ok orb st t lv
proof (induction Bs arbitrary: t0)
  case Nil
  then show ?case by simp
next
  case (Cons B Bs)
  note ok = Cons.prems(1) and orb = Cons.prems(2) and t = Cons.prems(4,5) and lv = Cons.prems(6)
  have okB: "band_ok d pA pB C la sg X B" using ok by (cases Bs) simp_all
  from Cons.prems(3) have stB: "state la X B (a t0) (b t0)" by simp
  show ?case
  proof (cases "bot B \<le> L (a t) (b t)")
    case True
    have o: "orbit_on {t0..t} a b" by (rule orbit_on_subset[OF orb]) (use t in auto)
    have "state la X B (a t) (b t)" by (rule band_step[OF okB o stB True]) (use t in auto)
    then show ?thesis by auto
  next
    case False
    then have below: "L (a t) (b t) < bot B" by simp
    obtain B' Bs' where Bs: "Bs = B' # Bs'"
    proof (cases Bs)
      case Nil
      then show ?thesis using lv below by simp
    next
      case (Cons B' Bs')
      then show ?thesis using that by blast
    qed
    from ok Bs have lk: "band_link C pA pB B B'"
      and ok': "chain_ok d pA pB C la sg X (B' # Bs')" by simp_all
    have okB': "band_ok d pA pB C la sg X B'" using ok' by (cases Bs') simp_all
    have cont: "isCont (\<lambda>s. L (a s) (b s)) s" if "t0 \<le> s" "s \<le> t" for s
      by (rule DERIV_isCont[OF dissipation[OF orb]]) (use that t in auto)
    from stB have "bot B \<le> L (a t0) (b t0)" by (simp add: state_def)
    then have "\<exists>\<tau>. t0 \<le> \<tau> \<and> \<tau> \<le> t \<and> L (a \<tau>) (b \<tau>) = bot B"
      using below t(1) cont
      by (intro IVT2[where f = "\<lambda>s. L (a s) (b s)" and a = t0 and b = t and y = "bot B"]) auto
    then obtain \<tau> where \<tau>: "t0 \<le> \<tau>" "\<tau> \<le> t" "L (a \<tau>) (b \<tau>) = bot B" by blast
    have o1: "orbit_on {t0..\<tau>} a b" by (rule orbit_on_subset[OF orb]) (use \<tau> t in auto)
    have s1: "state la X B (a \<tau>) (b \<tau>)" by (rule band_step[OF okB o1 stB]) (use \<tau> in auto)
    have btB': "bot B' \<le> top B'" using okB' by (simp add: band_ok_def)
    have s2: "state la X B' (a \<tau>) (b \<tau>)" by (rule link_step[OF okB btB' lk s1 \<tau>(3)])
    have o2: "orbit_on {\<tau>..T} a b" by (rule orbit_on_subset[OF orb]) (use \<tau> in auto)
    have "\<exists>B'' \<in> set Bs. state la X B'' (a t) (b t)"
      by (rule Cons.IH[OF _ o2]) (use ok' Bs s2 \<tau> t lv in auto)
    then show ?thesis by auto
  qed
qed


section \<open>From one box to the next\<close>

text \<open>
  The edge tests in the form used here: with \<open>M = sg * L\<close>, which decreases
  along the travel coordinate, \<open>M\<close> is above \<open>sg * c\<close> on the lower travel
  edge and below it on the upper one, for every level \<open>c\<close> of the band.
\<close>

lemma edges_b:
  assumes ok: "edges_ok d pA pB C True sg X ct cb" and sg: "sg = 1 \<or> sg = - 1"
    and p: "alo X \<le> p" "p \<le> ahi X" and c: "cb \<le> c" "c \<le> ct"
  shows "sg * c < sg * L p (blo X) \<and> sg * L p (bhi X) < sg * c"
proof -
  define q_in where "q_in = (if sg = 1 then blo X else bhi X)"
  define q_out where "q_out = (if sg = 1 then bhi X else blo X)"
  from ok have
    P: "pos_on d [C - ct, - 2 * pev pB q_in, pev pA q_in] (alo X) (ahi X)"
    and N: "neg_on d [C - cb, - 2 * pev pB q_out, pev pA q_out] (alo X) (ahi X)"
    by (simp_all add: edges_ok_def Let_def q_in_def q_out_def)
  have hi: "ct < L p q_in"
    using pos_on_sound[OF P p] by (simp add: L_def power2_eq_square algebra_simps)
  have lo: "L p q_out < cb"
    using neg_on_sound[OF N p] by (simp add: L_def power2_eq_square algebra_simps)
  from sg show ?thesis
  proof
    assume "sg = 1" then show ?thesis using hi lo c by (simp add: q_in_def q_out_def)
  next
    assume "sg = - 1" then show ?thesis using hi lo c by (simp add: q_in_def q_out_def)
  qed
qed

lemma edges_a:
  assumes ok: "edges_ok d pA pB C False sg X ct cb" and sg: "sg = 1 \<or> sg = - 1"
    and q: "blo X \<le> q" "q \<le> bhi X" and c: "cb \<le> c" "c \<le> ct"
  shows "sg * c < sg * L (alo X) q \<and> sg * L (ahi X) q < sg * c"
proof -
  define p_in where "p_in = (if sg = 1 then alo X else ahi X)"
  define p_out where "p_out = (if sg = 1 then ahi X else alo X)"
  from ok have
    P: "pos_on d (padd [C - ct] (psub (smul (p_in * p_in) pA) (smul (2 * p_in) pB))) (blo X) (bhi X)"
    and N: "neg_on d (padd [C - cb] (psub (smul (p_out * p_out) pA) (smul (2 * p_out) pB)))
        (blo X) (bhi X)"
    by (simp_all add: edges_ok_def Let_def p_in_def p_out_def)
  have hi: "ct < L p_in q"
    using pos_on_sound[OF P q] by (simp add: L_def power2_eq_square algebra_simps)
  have lo: "L p_out q < cb"
    using neg_on_sound[OF N q] by (simp add: L_def power2_eq_square algebra_simps)
  from sg show ?thesis
  proof
    assume "sg = 1" then show ?thesis using hi lo c by (simp add: p_in_def p_out_def)
  next
    assume "sg = - 1" then show ?thesis using hi lo c by (simp add: p_in_def p_out_def)
  qed
qed

lemma mono_b:
  assumes sg: "sg = 1 \<or> sg = - 1"
    and tr: "\<And>y. lo \<le> y \<Longrightarrow> y \<le> hi \<Longrightarrow> 0 < sg * Fb p y"
    and y: "lo \<le> y1" "y1 < y2" "y2 \<le> hi"
  shows "sg * L p y2 < sg * L p y1"
  using sg
proof
  assume s: "sg = 1"
  have "L p y2 < L p y1"
  proof (rule DERIV_neg_imp_decreasing[OF y(2)])
    fix r assume "y1 \<le> r" "r \<le> y2"
    then have "0 < sg * Fb p r" using tr y by simp
    with s L_dq[of p r] show "\<exists>z. ((\<lambda>r. L p r) has_real_derivative z) (at r) \<and> z < 0" by auto
  qed
  with s show ?thesis by simp
next
  assume s: "sg = - 1"
  have "L p y1 < L p y2"
  proof (rule DERIV_pos_imp_increasing[OF y(2)])
    fix r assume "y1 \<le> r" "r \<le> y2"
    then have "0 < sg * Fb p r" using tr y by simp
    with s L_dq[of p r] show "\<exists>z. ((\<lambda>r. L p r) has_real_derivative z) (at r) \<and> 0 < z" by auto
  qed
  with s show ?thesis by simp
qed

lemma mono_a:
  assumes sg: "sg = 1 \<or> sg = - 1"
    and tr: "\<And>x. lo \<le> x \<Longrightarrow> x \<le> hi \<Longrightarrow> 0 < sg * Fa x q"
    and x: "lo \<le> x1" "x1 < x2" "x2 \<le> hi"
  shows "sg * L x2 q < sg * L x1 q"
  using sg
proof
  assume s: "sg = 1"
  have "L x2 q < L x1 q"
  proof (rule DERIV_neg_imp_decreasing[OF x(2)])
    fix r assume "x1 \<le> r" "r \<le> x2"
    then have "0 < sg * Fa r q" using tr x by simp
    with s L_dp[of q r] show "\<exists>z. ((\<lambda>r. L r q) has_real_derivative z) (at r) \<and> z < 0" by auto
  qed
  with s show ?thesis by simp
next
  assume s: "sg = - 1"
  have "L x1 q < L x2 q"
  proof (rule DERIV_pos_imp_increasing[OF x(2)])
    fix r assume "x1 \<le> r" "r \<le> x2"
    then have "0 < sg * Fa r q" using tr x by simp
    with s L_dp[of q r] show "\<exists>z. ((\<lambda>r. L r q) has_real_derivative z) (at r) \<and> 0 < z" by auto
  qed
  with s show ?thesis by simp
qed

text \<open>
  A point of the first box at the top level of a band of the second, between
  that band's arcs, is in the second box: the loss is strictly monotone along
  the travel coordinate over both boxes, and on the second box's travel edges
  it is on either side of that level.
\<close>

lemma box_step:
  assumes trX: "travel_ok d pA pB la sg X"
    and ok': "band_ok d pA pB C la sg X' B'"
    and bl: "box_link la X X'"
    and st: "state la X B' p q" and lv: "L p q = top B'"
  shows "state la X' B' p q"
proof -
  from ok' have tr': "travel_ok d pA pB la sg X'"
    and ed': "edges_ok d pA pB C la sg X' (top B') (bot B')"
    and ah: "arc_in d X' (uh B') (vh B')" and al: "arc_in d X' (ul B') (vl B')"
    and bt: "bot B' \<le> top B'" by (simp_all add: band_ok_def)
  from tr' have sg: "sg = 1 \<or> sg = - 1" by (simp add: travel_ok_def)
  from st obtain sh sl where bx: "alo X \<le> p" "p \<le> ahi X" "blo X \<le> q" "q \<le> bhi X"
    and h: "0 \<le> sh" "sh \<le> 1" "lat la p q \<le> lat la (pev (uh B') sh) (pev (vh B') sh)"
    and l: "0 \<le> sl" "sl \<le> 1" "lat la (pev (ul B') sl) (pev (vl B') sl) \<le> lat la p q"
    by (auto simp: state_def)
  note inh = arc_in_sound[OF ah h(1,2)] and inl = arc_in_sound[OF al l(1,2)]
  have "alo X' \<le> p \<and> p \<le> ahi X' \<and> blo X' \<le> q \<and> q \<le> bhi X'"
  proof (cases la)
    case True
    have pl: "alo X' \<le> p" "p \<le> ahi X'" using inh inl h(3) l(3) True by (simp_all add: lat_def)
    from bl True have ov: "blo X' \<le> bhi X" "blo X \<le> bhi X'" by (simp_all add: box_link_def)
    define lo where "lo = min (blo X) (blo X')"
    define hi where "hi = max (bhi X) (bhi X')"
    have sgn: "0 < sg * Fb p y" if "lo \<le> y" "y \<le> hi" for y
    proof -
      from that ov have "(blo X \<le> y \<and> y \<le> bhi X) \<or> (blo X' \<le> y \<and> y \<le> bhi X')"
        by (auto simp: lo_def hi_def min_def max_def split: if_splits)
      then show ?thesis
        using travel_sound[OF trX bx(1,2), of y] travel_sound[OF tr' pl, of y] True
        by (auto simp: Ftrv_def)
    qed
    have E: "sg * top B' < sg * L p (blo X') \<and> sg * L p (bhi X') < sg * top B'"
      by (rule edges_b[OF _ sg pl bt order_refl]) (use ed' True in simp)
    have M: "sg * L p y2 < sg * L p y1" if "lo \<le> y1" "y1 < y2" "y2 \<le> hi" for y1 y2
      by (rule mono_b[OF sg sgn that])
    have rng: "lo \<le> q" "q \<le> hi" "lo \<le> blo X'" "bhi X' \<le> hi"
      using bx by (auto simp: lo_def hi_def)
    have "blo X' < q"
    proof (rule ccontr)
      assume "\<not> blo X' < q"
      then consider "q = blo X'" | "q < blo X'" by linarith
      then show False
      proof cases
        case 1 then show ?thesis using E lv by simp
      next
        case 2
        have "sg * L p (blo X') < sg * L p q" by (rule M) (use 2 rng inh in auto)
        then show ?thesis using E lv by simp
      qed
    qed
    moreover have "q < bhi X'"
    proof (rule ccontr)
      assume "\<not> q < bhi X'"
      then consider "q = bhi X'" | "bhi X' < q" by linarith
      then show False
      proof cases
        case 1 then show ?thesis using E lv by simp
      next
        case 2
        have "sg * L p q < sg * L p (bhi X')" by (rule M) (use 2 rng inh in auto)
        then show ?thesis using E lv by simp
      qed
    qed
    ultimately show ?thesis using pl by simp
  next
    case False
    have ql: "blo X' \<le> q" "q \<le> bhi X'" using inh inl h(3) l(3) False by (simp_all add: lat_def)
    from bl False have ov: "alo X' \<le> ahi X" "alo X \<le> ahi X'" by (simp_all add: box_link_def)
    define lo where "lo = min (alo X) (alo X')"
    define hi where "hi = max (ahi X) (ahi X')"
    have sgn: "0 < sg * Fa x q" if "lo \<le> x" "x \<le> hi" for x
    proof -
      from that ov have "(alo X \<le> x \<and> x \<le> ahi X) \<or> (alo X' \<le> x \<and> x \<le> ahi X')"
        by (auto simp: lo_def hi_def min_def max_def split: if_splits)
      then show ?thesis
        using travel_sound[OF trX _ _ bx(3,4), of x] travel_sound[OF tr' _ _ ql, of x] False
        by (auto simp: Ftrv_def)
    qed
    have E: "sg * top B' < sg * L (alo X') q \<and> sg * L (ahi X') q < sg * top B'"
      by (rule edges_a[OF _ sg ql bt order_refl]) (use ed' False in simp)
    have M: "sg * L x2 q < sg * L x1 q" if "lo \<le> x1" "x1 < x2" "x2 \<le> hi" for x1 x2
      by (rule mono_a[OF sg sgn that])
    have rng: "lo \<le> p" "p \<le> hi" "lo \<le> alo X'" "ahi X' \<le> hi"
      using bx by (auto simp: lo_def hi_def)
    have "alo X' < p"
    proof (rule ccontr)
      assume "\<not> alo X' < p"
      then consider "p = alo X'" | "p < alo X'" by linarith
      then show False
      proof cases
        case 1 then show ?thesis using E lv by simp
      next
        case 2
        have "sg * L (alo X') q < sg * L p q" by (rule M) (use 2 rng inh in auto)
        then show ?thesis using E lv by simp
      qed
    qed
    moreover have "p < ahi X'"
    proof (rule ccontr)
      assume "\<not> p < ahi X'"
      then consider "p = ahi X'" | "ahi X' < p" by linarith
      then show False
      proof cases
        case 1 then show ?thesis using E lv by simp
      next
        case 2
        have "sg * L p q < sg * L (ahi X') q" by (rule M) (use 2 rng inh in auto)
        then show ?thesis using E lv by simp
      qed
    qed
    ultimately show ?thesis using ql by simp
  qed
  with st show ?thesis unfolding state_def by auto
qed

lemma run_step:
  assumes okB: "band_ok d pA pB C la sg X B" and okB': "band_ok d pA pB C la sg X' B'"
    and lk: "band_link C pA pB B B'" and bl: "box_link la X X'"
    and st: "state la X B p q" and lv: "L p q = bot B"
  shows "state la X' B' p q"
proof -
  from okB' have bt: "bot B' \<le> top B'" by (simp add: band_ok_def)
  from okB have trX: "travel_ok d pA pB la sg X" by (simp add: band_ok_def)
  from lk have tb: "top B' = bot B" by (simp add: band_link_def)
  have s: "state la X B' p q" by (rule link_step[OF okB bt lk st lv])
  show ?thesis by (rule box_step[OF trX okB' bl s]) (simp add: lv tb)
qed

section \<open>The run\<close>

text \<open>
  As \<open>chain_sound\<close>, with a box for every band: an orbit in the state of the
  first band is, while its level is at or above the bottom of the last band, in
  the state of one of the bands, in that band's box.
\<close>

theorem run_sound:
  assumes ok: "run_ok d pA pB C la sg cs"
    and orb: "orbit_on {t0..T} a b"
    and st: "state la (fst (hd cs)) (snd (hd cs)) (a t0) (b t0)"
    and t: "t0 \<le> t" "t \<le> T"
    and lv: "bot (snd (last cs)) \<le> L (a t) (b t)"
  shows "\<exists>c \<in> set cs. state la (fst c) (snd c) (a t) (b t)"
  using ok orb st t lv
proof (induction cs arbitrary: t0)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  note ok = Cons.prems(1) and orb = Cons.prems(2) and t = Cons.prems(4,5) and lv = Cons.prems(6)
  obtain X B where c: "c = (X, B)" by (cases c)
  have okB: "band_ok d pA pB C la sg X B" using ok c by (cases cs) auto
  from Cons.prems(3) c have stB: "state la X B (a t0) (b t0)" by simp
  show ?case
  proof (cases "bot B \<le> L (a t) (b t)")
    case True
    have o: "orbit_on {t0..t} a b" by (rule orbit_on_subset[OF orb]) (use t in auto)
    have "state la X B (a t) (b t)" by (rule band_step[OF okB o stB True]) (use t in auto)
    then show ?thesis using c by auto
  next
    case False
    then have below: "L (a t) (b t) < bot B" by simp
    obtain X' B' cs' where cs: "cs = (X', B') # cs'"
    proof (cases cs)
      case Nil
      then show ?thesis using lv below c by simp
    next
      case (Cons c' cs')
      then show ?thesis using that by (cases c') blast
    qed
    from ok c cs have lk: "band_link C pA pB B B'" and bl: "box_link la X X'"
      and ok': "run_ok d pA pB C la sg ((X', B') # cs')" by simp_all
    have okB': "band_ok d pA pB C la sg X' B'" using ok' by (cases cs') auto
    have cont: "isCont (\<lambda>s. L (a s) (b s)) s" if "t0 \<le> s" "s \<le> t" for s
      by (rule DERIV_isCont[OF dissipation[OF orb]]) (use that t in auto)
    from stB have "bot B \<le> L (a t0) (b t0)" by (simp add: state_def)
    then have "\<exists>\<tau>. t0 \<le> \<tau> \<and> \<tau> \<le> t \<and> L (a \<tau>) (b \<tau>) = bot B"
      using below t(1) cont
      by (intro IVT2[where f = "\<lambda>s. L (a s) (b s)" and a = t0 and b = t and y = "bot B"]) auto
    then obtain \<tau> where \<tau>: "t0 \<le> \<tau>" "\<tau> \<le> t" "L (a \<tau>) (b \<tau>) = bot B" by blast
    have o1: "orbit_on {t0..\<tau>} a b" by (rule orbit_on_subset[OF orb]) (use \<tau> t in auto)
    have s1: "state la X B (a \<tau>) (b \<tau>)" by (rule band_step[OF okB o1 stB]) (use \<tau> in auto)
    have s2: "state la X' B' (a \<tau>) (b \<tau>)" by (rule run_step[OF okB okB' lk bl s1 \<tau>(3)])
    have o2: "orbit_on {\<tau>..T} a b" by (rule orbit_on_subset[OF orb]) (use \<tau> in auto)
    have "\<exists>c'' \<in> set cs. state la (fst c'') (snd c'') (a t) (b t)"
      by (rule Cons.IH[OF _ o2]) (use ok' cs s2 \<tau> t lv in auto)
    then show ?thesis by auto
  qed
qed


section \<open>The change of travel coordinate\<close>

text \<open>
  In a box where both field components keep one sign, two points of one level
  are in the same order in both coordinates, or in opposite orders, according
  to the signs.
\<close>

lemma level_order:
  assumes tr: "travel_ok d pA pB la sg X" and tr': "travel_ok d pA pB (\<not> la) sg' X"
    and b1: "alo X \<le> p1" "p1 \<le> ahi X" "blo X \<le> q1" "q1 \<le> bhi X"
    and b2: "alo X \<le> p2" "p2 \<le> ahi X" "blo X \<le> q2" "q2 \<le> bhi X"
    and eq: "L p1 q1 = L p2 q2" and le: "lat la p1 q1 \<le> lat la p2 q2"
  shows "if sg * sg' = 1 then lat (\<not> la) p2 q2 \<le> lat (\<not> la) p1 q1
    else lat (\<not> la) p1 q1 \<le> lat (\<not> la) p2 q2"
proof -
  from tr have sgc: "sg = 1 \<or> sg = - 1" by (simp add: travel_ok_def)
  from tr' have sgc': "sg' = 1 \<or> sg' = - 1" by (simp add: travel_ok_def)
  show ?thesis
  proof (cases la)
    case True
    note la = True
    have fb: "0 < sg * Fb p y" if "alo X \<le> p" "p \<le> ahi X" "blo X \<le> y" "y \<le> bhi X" for p y
      using travel_sound[OF tr that] la by (simp add: Ftrv_def)
    have fa: "0 < sg' * Fa x y" if "alo X \<le> x" "x \<le> ahi X" "blo X \<le> y" "y \<le> bhi X" for x y
      using travel_sound[OF tr' that] la by (simp add: Ftrv_def)
    have mb: "sg * L p y2 < sg * L p y1"
      if "alo X \<le> p" "p \<le> ahi X" "blo X \<le> y1" "y1 < y2" "y2 \<le> bhi X" for p y1 y2
      by (rule mono_b[OF sgc _ that(3,4,5)]) (rule fb[OF that(1,2)])
    have ma: "sg' * L x2 y < sg' * L x1 y"
      if "blo X \<le> y" "y \<le> bhi X" "alo X \<le> x1" "x1 < x2" "x2 \<le> ahi X" for y x1 x2
      by (rule mono_a[OF sgc' _ that(3,4,5)]) (rule fa[OF _ _ that(1,2)])
    from le la have ple: "p1 \<le> p2" by (simp add: lat_def)
    have "if sg * sg' = 1 then q2 \<le> q1 else q1 \<le> q2"
    proof (cases "p1 = p2")
      case True
      have "q1 = q2"
      proof (rule ccontr)
        assume "q1 \<noteq> q2"
        then consider "q1 < q2" | "q2 < q1" by linarith
        then show False
        proof cases
          case 1
          from mb[OF b1(1,2) b1(3) 1 b2(4)] eq True show False by simp
        next
          case 2
          from mb[OF b1(1,2) b2(3) 2 b1(4)] eq True show False by simp
        qed
      qed
      then show ?thesis by simp
    next
      case False
      then have lt: "p1 < p2" using ple by simp
      have A: "sg' * L p2 q2 < sg' * L p1 q2" by (rule ma[OF b2(3,4) b1(1) lt b2(2)])
      show ?thesis
      proof (cases "sg * sg' = 1")
        case True
        have "q2 \<le> q1"
        proof (rule ccontr)
          assume "\<not> q2 \<le> q1"
          then have "q1 < q2" by simp
          from mb[OF b1(1,2) b1(3) this b2(4)] have "sg * L p1 q2 < sg * L p1 q1" .
          with A eq True sgc sgc' show False by auto
        qed
        with True show ?thesis by simp
      next
        case False
        have "q1 \<le> q2"
        proof (rule ccontr)
          assume "\<not> q1 \<le> q2"
          then have "q2 < q1" by simp
          from mb[OF b1(1,2) b2(3) this b1(4)] have "sg * L p1 q1 < sg * L p1 q2" .
          with A eq False sgc sgc' show False by auto
        qed
        with False show ?thesis by simp
      qed
    qed
    then show ?thesis using la by (simp add: lat_def)
  next
    case False
    note la = False
    have fa: "0 < sg * Fa x y" if "alo X \<le> x" "x \<le> ahi X" "blo X \<le> y" "y \<le> bhi X" for x y
      using travel_sound[OF tr that] la by (simp add: Ftrv_def)
    have fb: "0 < sg' * Fb p y" if "alo X \<le> p" "p \<le> ahi X" "blo X \<le> y" "y \<le> bhi X" for p y
      using travel_sound[OF tr' that] la by (simp add: Ftrv_def)
    have ma: "sg * L x2 y < sg * L x1 y"
      if "blo X \<le> y" "y \<le> bhi X" "alo X \<le> x1" "x1 < x2" "x2 \<le> ahi X" for y x1 x2
      by (rule mono_a[OF sgc _ that(3,4,5)]) (rule fa[OF _ _ that(1,2)])
    have mb: "sg' * L p y2 < sg' * L p y1"
      if "alo X \<le> p" "p \<le> ahi X" "blo X \<le> y1" "y1 < y2" "y2 \<le> bhi X" for p y1 y2
      by (rule mono_b[OF sgc' _ that(3,4,5)]) (rule fb[OF that(1,2)])
    from le la have qle: "q1 \<le> q2" by (simp add: lat_def)
    have "if sg * sg' = 1 then p2 \<le> p1 else p1 \<le> p2"
    proof (cases "q1 = q2")
      case True
      have "p1 = p2"
      proof (rule ccontr)
        assume "p1 \<noteq> p2"
        then consider "p1 < p2" | "p2 < p1" by linarith
        then show False
        proof cases
          case 1
          from ma[OF b1(3,4) b1(1) 1 b2(2)] eq True show False by simp
        next
          case 2
          from ma[OF b1(3,4) b2(1) 2 b1(2)] eq True show False by simp
        qed
      qed
      then show ?thesis by simp
    next
      case False
      then have lt: "q1 < q2" using qle by simp
      have A: "sg' * L p2 q2 < sg' * L p2 q1" by (rule mb[OF b2(1,2) b1(3) lt b2(4)])
      show ?thesis
      proof (cases "sg * sg' = 1")
        case True
        have "p2 \<le> p1"
        proof (rule ccontr)
          assume "\<not> p2 \<le> p1"
          then have "p1 < p2" by simp
          from ma[OF b1(3,4) b1(1) this b2(2)] have "sg * L p2 q1 < sg * L p1 q1" .
          with A eq True sgc sgc' show False by auto
        qed
        with True show ?thesis by simp
      next
        case False
        have "p1 \<le> p2"
        proof (rule ccontr)
          assume "\<not> p1 \<le> p2"
          then have "p2 < p1" by simp
          from ma[OF b1(3,4) b2(1) this b1(2)] have "sg * L p1 q1 < sg * L p2 q1" .
          with A eq False sgc sgc' show False by auto
        qed
        with False show ?thesis by simp
      qed
    qed
    then show ?thesis using la by (simp add: lat_def)
  qed
qed

lemma stateI:
  assumes "alo X \<le> p" "p \<le> ahi X" "blo X \<le> q" "q \<le> bhi X" "bot B \<le> L p q" "L p q \<le> top B"
    and "0 \<le> sh" "sh \<le> 1" "0 \<le> sl" "sl \<le> 1"
    and "L (pev (uh B) sh) (pev (vh B) sh) = L p q" "L (pev (ul B) sl) (pev (vl B) sl) = L p q"
    and "lat la (pev (ul B) sl) (pev (vl B) sl) \<le> lat la p q"
    and "lat la p q \<le> lat la (pev (uh B) sh) (pev (vh B) sh)"
  shows "state la X B p q"
  unfolding state_def using assms by blast

text \<open>The same state read in the other chart, in the same box.\<close>

lemma flip_state:
  assumes tr: "travel_ok d pA pB la sg X" and tr': "travel_ok d pA pB (\<not> la) sg' X"
    and ah: "arc_in d X (uh B) (vh B)" and al: "arc_in d X (ul B) (vl B)"
    and st: "state la X B p q"
  shows "state (\<not> la) X (bflip (sg * sg' = 1) B) p q"
proof -
  from st obtain sh sl where bx: "alo X \<le> p" "p \<le> ahi X" "blo X \<le> q" "q \<le> bhi X"
    and lev: "bot B \<le> L p q" "L p q \<le> top B"
    and h: "0 \<le> sh" "sh \<le> 1" "L (pev (uh B) sh) (pev (vh B) sh) = L p q"
      "lat la p q \<le> lat la (pev (uh B) sh) (pev (vh B) sh)"
    and l: "0 \<le> sl" "sl \<le> 1" "L (pev (ul B) sl) (pev (vl B) sl) = L p q"
      "lat la (pev (ul B) sl) (pev (vl B) sl) \<le> lat la p q"
    by (auto simp: state_def)
  note ih = arc_in_sound[OF ah h(1,2)] and il = arc_in_sound[OF al l(1,2)]
  have oh: "if sg * sg' = 1
      then lat (\<not> la) (pev (uh B) sh) (pev (vh B) sh) \<le> lat (\<not> la) p q
      else lat (\<not> la) p q \<le> lat (\<not> la) (pev (uh B) sh) (pev (vh B) sh)"
    by (rule level_order[OF tr tr' bx _ _ _ _ _ h(4)]) (use ih h(3) in auto)
  have ol: "if sg * sg' = 1
      then lat (\<not> la) p q \<le> lat (\<not> la) (pev (ul B) sl) (pev (vl B) sl)
      else lat (\<not> la) (pev (ul B) sl) (pev (vl B) sl) \<le> lat (\<not> la) p q"
    by (rule level_order[OF tr tr' _ _ _ _ bx _ l(4)]) (use il l(3) in auto)
  show ?thesis
  proof (cases "sg * sg' = 1")
    case True
    show ?thesis
      by (rule stateI[where sh = sl and sl = sh])
        (use True bx lev h l oh ol in \<open>simp_all add: bflip_def\<close>)
  next
    case False
    show ?thesis
      by (rule stateI[where sh = sh and sl = sl])
        (use False bx lev h l oh ol in \<open>simp_all add: bflip_def\<close>)
  qed
qed

text \<open>From the last band of a run to the first band of the next, in the other chart.\<close>

lemma flip_step:
  assumes okB: "band_ok d pA pB C la sg X B"
    and tr': "travel_ok d pA pB (\<not> la) sg' X"
    and okB': "band_ok d pA pB C (\<not> la) sg' X' B'"
    and lk: "band_link C pA pB (bflip (sg * sg' = 1) B) B'"
    and bl: "box_link (\<not> la) X X'"
    and st: "state la X B p q" and lv: "L p q = bot B"
  shows "state (\<not> la) X' B' p q"
proof -
  from okB have tr: "travel_ok d pA pB la sg X"
    and ah: "arc_in d X (uh B) (vh B)" and al: "arc_in d X (ul B) (vl B)"
    and dh: "pos_on d (dot_p pA pB (uh B) (vh B)) 0 1"
    and dl: "pos_on d (dot_p pA pB (ul B) (vl B)) 0 1"
    by (simp_all add: band_ok_def)
  from okB' have bt: "bot B' \<le> top B'" by (simp add: band_ok_def)
  let ?F = "bflip (sg * sg' = 1) B"
  have s1: "state (\<not> la) X ?F p q" by (rule flip_state[OF tr tr' ah al st])
  have dF: "pos_on d (dot_p pA pB (uh ?F) (vh ?F)) 0 1" "pos_on d (dot_p pA pB (ul ?F) (vl ?F)) 0 1"
    using dh dl by (simp_all add: bflip_def)
  have lvF: "L p q = bot ?F" using lv by (simp add: bflip_def)
  have s2: "state (\<not> la) X B' p q" by (rule link_step0[OF dF bt lk s1 lvF])
  from lk have "top B' = bot ?F" by (simp add: band_link_def)
  then have lt: "L p q = top B'" using lvF by simp
  show ?thesis by (rule box_step[OF tr' okB' bl s2 lt])
qed

section \<open>The ladder\<close>

lemma run_hd_ok:
  "run_ok d pA pB C la sg cs \<Longrightarrow> band_ok d pA pB C la sg (fst (hd cs)) (snd (hd cs))"
proof (cases cs)
  case Nil
  then show "run_ok d pA pB C la sg cs \<Longrightarrow> ?thesis" by simp
next
  case (Cons c cs2)
  obtain X B where c: "c = (X, B)" by (cases c)
  show "run_ok d pA pB C la sg cs \<Longrightarrow> ?thesis" using Cons c by (cases cs2) auto
qed

lemma run_last_ok:
  "run_ok d pA pB C la sg cs \<Longrightarrow> band_ok d pA pB C la sg (fst (last cs)) (snd (last cs))"
proof (induction cs)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  note IH = Cons.IH and pr = Cons.prems
  obtain X B where c: "c = (X, B)" by (cases c)
  show ?case
  proof (cases cs)
    case Nil
    then show ?thesis using pr c by simp
  next
    case (Cons c2 cs2)
    obtain X2 B2 where c2: "c2 = (X2, B2)" by (cases c2)
    from pr c Cons c2 have "run_ok d pA pB C la sg cs" by simp
    from IH[OF this] show ?thesis using Cons by simp
  qed
qed

lemma run_bot_le: "run_ok d pA pB C la sg cs \<Longrightarrow> bot (snd (last cs)) \<le> bot (snd (hd cs))"
proof (induction cs)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  note IH = Cons.IH and pr = Cons.prems
  obtain X B where c: "c = (X, B)" by (cases c)
  show ?case
  proof (cases cs)
    case Nil
    then show ?thesis by simp
  next
    case (Cons c2 cs2)
    obtain X2 B2 where c2: "c2 = (X2, B2)" by (cases c2)
    from pr c Cons c2 have lk: "band_link C pA pB B B2" and ok2: "run_ok d pA pB C la sg cs"
      by simp_all
    have b2: "band_ok d pA pB C la sg X2 B2" using run_hd_ok[OF ok2] Cons c2 by simp
    have "bot (snd (last cs)) \<le> bot B2" using IH[OF ok2] Cons c2 by simp
    also have "bot B2 \<le> top B2" using b2 by (simp add: band_ok_def)
    also have "top B2 = bot B" using lk by (simp add: band_link_def)
    finally show ?thesis using c Cons by simp
  qed
qed

text \<open>An orbit that goes below a run is, at the bottom level, in the state of its last band.\<close>

lemma run_reach:
  assumes ok: "run_ok d pA pB C la sg cs" and orb: "orbit_on {t0..T} a b"
    and st: "state la (fst (hd cs)) (snd (hd cs)) (a t0) (b t0)"
    and t: "t0 \<le> T" and lv: "L (a T) (b T) \<le> bot (snd (last cs))"
  shows "\<exists>\<tau>. t0 \<le> \<tau> \<and> \<tau> \<le> T \<and> L (a \<tau>) (b \<tau>) = bot (snd (last cs))
    \<and> state la (fst (last cs)) (snd (last cs)) (a \<tau>) (b \<tau>)"
  using ok orb st t lv
proof (induction cs arbitrary: t0)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  note IH = Cons.IH and ok = Cons.prems(1) and orb = Cons.prems(2) and t = Cons.prems(4)
    and lv = Cons.prems(5)
  obtain X B where c: "c = (X, B)" by (cases c)
  have okB: "band_ok d pA pB C la sg X B" using run_hd_ok[OF ok] c by simp
  from Cons.prems(3) c have stB: "state la X B (a t0) (b t0)" by simp
  have le: "bot (snd (last (c # cs))) \<le> bot B" using run_bot_le[OF ok] c by simp
  have cont: "isCont (\<lambda>s. L (a s) (b s)) s" if "t0 \<le> s" "s \<le> T" for s
    by (rule DERIV_isCont[OF dissipation[OF orb]]) (use that in auto)
  from stB have top0: "bot B \<le> L (a t0) (b t0)" by (simp add: state_def)
  have "L (a T) (b T) \<le> bot B" using lv le by simp
  then have "\<exists>\<tau>. t0 \<le> \<tau> \<and> \<tau> \<le> T \<and> L (a \<tau>) (b \<tau>) = bot B"
    using top0 t cont
    by (intro IVT2[where f = "\<lambda>s. L (a s) (b s)" and a = t0 and b = T and y = "bot B"]) auto
  then obtain \<tau> where \<tau>: "t0 \<le> \<tau>" "\<tau> \<le> T" "L (a \<tau>) (b \<tau>) = bot B" by blast
  have o1: "orbit_on {t0..\<tau>} a b" by (rule orbit_on_subset[OF orb]) (use \<tau> in auto)
  have s1: "state la X B (a \<tau>) (b \<tau>)" by (rule band_step[OF okB o1 stB]) (use \<tau> in auto)
  show ?case
  proof (cases cs)
    case Nil
    then show ?thesis using \<tau> s1 c by auto
  next
    case (Cons c2 cs2)
    obtain X2 B2 where c2: "c2 = (X2, B2)" by (cases c2)
    from ok c Cons c2 have lk: "band_link C pA pB B B2" and bl: "box_link la X X2"
      and ok2: "run_ok d pA pB C la sg cs" by simp_all
    have okB2: "band_ok d pA pB C la sg X2 B2" using run_hd_ok[OF ok2] Cons c2 by simp
    have s2: "state la X2 B2 (a \<tau>) (b \<tau>)" by (rule run_step[OF okB okB2 lk bl s1 \<tau>(3)])
    have o2: "orbit_on {\<tau>..T} a b" by (rule orbit_on_subset[OF orb]) (use \<tau> in auto)
    have "\<exists>\<tau>'. \<tau> \<le> \<tau>' \<and> \<tau>' \<le> T \<and> L (a \<tau>') (b \<tau>') = bot (snd (last cs))
        \<and> state la (fst (last cs)) (snd (last cs)) (a \<tau>') (b \<tau>')"
      by (rule IH[OF ok2 o2]) (use s2 Cons c2 \<tau> lv in auto)
    then obtain \<tau>' where "\<tau> \<le> \<tau>'" "\<tau>' \<le> T" "L (a \<tau>') (b \<tau>') = bot (snd (last cs))"
      "state la (fst (last cs)) (snd (last cs)) (a \<tau>') (b \<tau>')" by blast
    then show ?thesis using \<tau>(1) Cons by (intro exI[of _ \<tau>']) auto
  qed
qed

text \<open>
  If the checker accepts the ladder, an orbit in the state of its first band
  is, while its level is at or above the bottom of the last band of the last
  run, in the state of a band of one of the runs, in that run's chart.
\<close>

theorem ladder_sound:
  assumes ok: "ladder_ok d pA pB C rs" and orb: "orbit_on {t0..T} a b"
    and st: "state (rla (hd rs)) (fst (hd (rcs (hd rs)))) (snd (hd (rcs (hd rs)))) (a t0) (b t0)"
    and t: "t0 \<le> t" "t \<le> T"
    and lv: "bot (snd (last (rcs (last rs)))) \<le> L (a t) (b t)"
  shows "\<exists>r \<in> set rs. \<exists>c \<in> set (rcs r). state (rla r) (fst c) (snd c) (a t) (b t)"
  using ok orb st t lv
proof (induction rs arbitrary: t0)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  note IH = Cons.IH and ok = Cons.prems(1) and orb = Cons.prems(2) and t = Cons.prems(4,5)
    and lv = Cons.prems(6)
  have okr: "run_ok d pA pB C (rla r) (rsg r) (rcs r)" using ok by (cases rs) simp_all
  from Cons.prems(3)
  have st: "state (rla r) (fst (hd (rcs r))) (snd (hd (rcs r))) (a t0) (b t0)" by simp
  show ?case
  proof (cases "bot (snd (last (rcs r))) \<le> L (a t) (b t)")
    case True
    have "\<exists>c \<in> set (rcs r). state (rla r) (fst c) (snd c) (a t) (b t)"
      by (rule run_sound[OF okr orb st t True])
    then show ?thesis by auto
  next
    case False
    then have below: "L (a t) (b t) \<le> bot (snd (last (rcs r)))" by simp
    obtain r' rs' where rs: "rs = r' # rs'"
    proof (cases rs)
      case Nil
      then show ?thesis using lv False by simp
    next
      case (Cons r' rs')
      then show ?thesis using that by blast
    qed
    from ok rs have fl: "flip_ok d pA pB C r r'" and ok': "ladder_ok d pA pB C (r' # rs')"
      by simp_all
    have okr': "run_ok d pA pB C (rla r') (rsg r') (rcs r')" using ok' by (cases rs') simp_all
    have o1: "orbit_on {t0..t} a b" by (rule orbit_on_subset[OF orb]) (use t in auto)
    from run_reach[OF okr o1 st t(1) below] obtain \<tau> where \<tau>: "t0 \<le> \<tau>" "\<tau> \<le> t"
        "L (a \<tau>) (b \<tau>) = bot (snd (last (rcs r)))"
      and sl: "state (rla r) (fst (last (rcs r))) (snd (last (rcs r))) (a \<tau>) (b \<tau>)" by blast
    note okl = run_last_ok[OF okr] and okf = run_hd_ok[OF okr']
    from fl have la': "rla r' = (\<not> rla r)"
      and tr': "travel_ok d pA pB (rla r') (rsg r') (fst (last (rcs r)))"
      and lk: "band_link C pA pB (bflip (rsg r * rsg r' = 1) (snd (last (rcs r)))) (snd (hd (rcs r')))"
      and bl: "box_link (rla r') (fst (last (rcs r))) (fst (hd (rcs r')))"
      by (auto simp: flip_ok_def)
    have s': "state (rla r') (fst (hd (rcs r'))) (snd (hd (rcs r'))) (a \<tau>) (b \<tau>)"
      unfolding la'
      by (rule flip_step[OF okl tr'[unfolded la'] okf[unfolded la'] lk bl[unfolded la'] sl \<tau>(3)])
    have o2: "orbit_on {\<tau>..T} a b" by (rule orbit_on_subset[OF orb]) (use \<tau> in auto)
    have "\<exists>r'' \<in> set rs. \<exists>c \<in> set (rcs r''). state (rla r'') (fst c) (snd c) (a t) (b t)"
      by (rule IH[OF _ o2]) (use ok' rs s' \<tau> t lv in auto)
    then show ?thesis by auto
  qed
qed

end

end
