(*  spong: polynomials as coefficient lists, and a certified strict sign on an
    interval.  Everything here is executable on rational data.  Complex_Main only.  *)

theory Poly01
  imports Complex_Main
begin

text \<open>
  The exact tests behind a checked trace are strict signs of univariate
  polynomials on an interval. This theory has the polynomial arithmetic the
  checker computes with, each operation with its evaluation lemma, and a sign
  test whose answer \<open>True\<close> is a proof.
\<close>

section \<open>Coefficient lists\<close>

fun pev :: "real list \<Rightarrow> real \<Rightarrow> real" where
  "pev [] x = 0"
| "pev (c # p) x = c + x * pev p x"

fun padd :: "real list \<Rightarrow> real list \<Rightarrow> real list" where
  "padd [] q = q"
| "padd p [] = p"
| "padd (x # p) (y # q) = (x + y) # padd p q"

lemma pev_padd [simp]: "pev (padd p q) x = pev p x + pev q x"
  by (induction p q rule: padd.induct) (simp_all add: algebra_simps)

definition smul :: "real \<Rightarrow> real list \<Rightarrow> real list"
  where "smul c p = map (\<lambda>x. c * x) p"

lemma pev_smul [simp]: "pev (smul c p) x = c * pev p x"
  by (induction p) (simp_all add: smul_def algebra_simps)

fun pmul :: "real list \<Rightarrow> real list \<Rightarrow> real list" where
  "pmul [] q = []"
| "pmul p [] = []"
| "pmul (x # p) q = padd (smul x q) (0 # pmul p q)"

lemma pev_pmul [simp]: "pev (pmul p q) x = pev p x * pev q x"
  by (induction p q rule: pmul.induct) (simp_all add: algebra_simps)

definition psub :: "real list \<Rightarrow> real list \<Rightarrow> real list"
  where "psub p q = padd p (smul (- 1) q)"

lemma pev_psub [simp]: "pev (psub p q) x = pev p x - pev q x"
  by (simp add: psub_def)

fun pcomp :: "real list \<Rightarrow> real list \<Rightarrow> real list" where
  "pcomp [] q = []"
| "pcomp (c # p) q = padd [c] (pmul q (pcomp p q))"

lemma pev_pcomp [simp]: "pev (pcomp p q) x = pev p (pev q x)"
  by (induction p) simp_all

text \<open>The derivative, from $(c + x\,p)' = p + x\,p'$.\<close>

fun pder :: "real list \<Rightarrow> real list" where
  "pder [] = []"
| "pder (c # p) = padd p (0 # pder p)"

lemma pev_pder: "(pev p has_real_derivative pev (pder p) x) (at x)"
proof (induction p)
  case Nil
  have "pev [] = (\<lambda>x. 0)" by (rule ext) simp
  then show ?case by simp
next
  case (Cons c p)
  have f: "pev (c # p) = (\<lambda>x. c + x * pev p x)" by (rule ext) simp
  have "((\<lambda>x. c + x * pev p x) has_real_derivative 0 + (1 * pev p x + pev (pder p) x * x)) (at x)"
    by (rule DERIV_add[OF DERIV_const DERIV_mult[OF DERIV_ident Cons.IH]])
  then show ?case by (simp add: f algebra_simps)
qed

lemma pev_cont: "isCont (pev p) x"
  by (rule DERIV_isCont[OF pev_pder])

section \<open>A strict sign on the unit interval\<close>

text \<open>
  A polynomial of degree $n$ written as $\sum_m g_m\, t^{n-m} (1 - t)^m$ with
  every $g_m > 0$ is positive on $[0, 1]$: the $g_m$ are its Bernstein
  coefficients times binomials. \<open>bev\<close> evaluates such a form, with $s$ for
  $t$ and $w$ for $1 - t$.
\<close>

fun bev :: "real list \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "bev [] s w = 0"
| "bev (c # r) s w = c * s ^ length r + w * bev r s w"

lemma bev_pos:
  assumes ne: "g \<noteq> []" and pos: "list_all (\<lambda>x. 0 < x) g"
    and s0: "0 \<le> s" and w0: "0 \<le> w" and sw: "0 < s + w"
  shows "0 < bev g s w"
  using ne pos
proof (induction g)
  case Nil
  then show ?case by simp
next
  case (Cons c r)
  from Cons.prems(2) have c: "0 < c" and rp: "list_all (\<lambda>x. 0 < x) r" by simp_all
  show ?case
  proof (cases "r = []")
    case True
    then show ?thesis using c by simp
  next
    case False
    from Cons.IH[OF False rp] have ih: "0 < bev r s w" .
    have a: "0 \<le> c * s ^ length r" using c s0 by simp
    have b: "0 \<le> w * bev r s w" using w0 ih by simp
    show ?thesis
    proof (cases "0 < s")
      case True
      then have "0 < c * s ^ length r" using c by simp
      with b show ?thesis by (simp add: add_pos_nonneg)
    next
      case False
      then have "0 < w" using s0 sw by simp
      then have "0 < w * bev r s w" using ih by simp
      with a show ?thesis by (simp add: add_nonneg_pos)
    qed
  qed
qed

text \<open>
  The form of a polynomial, by additions alone. With $y = (1 - t)/t$ the form
  is $t^n G(y)$, and $G(y) = \sum_i p_i\,(1 + y)^{n-i}$: Horner's rule in
  $1 + y$, where a multiplication by $1 + y$ is one shifted addition.
\<close>

fun tsh :: "real list \<Rightarrow> real list \<Rightarrow> real list" where
  "tsh g [] = g"
| "tsh g (c # p) = tsh (padd [c] (padd (g @ [0]) (0 # g))) p"

lemma length_padd [simp]: "length (padd p q) = max (length p) (length q)"
  by (induction p q rule: padd.induct) simp_all

lemma length_tsh [simp]: "length (tsh g p) = length g + length p"
  by (induction p arbitrary: g) simp_all

lemma bev_padd: "length a = length b \<Longrightarrow> bev (padd a b) s w = bev a s w + bev b s w"
  by (induction a b rule: list_induct2) (simp_all add: algebra_simps)

lemma bev_snoc: "bev (a @ [x]) s w = s * bev a s w + x * w ^ length a"
  by (induction a) (simp_all add: algebra_simps)

lemma bev_step:
  "bev (padd [c] (padd (g @ [0]) (0 # g))) s w = (s + w) * bev g s w + c * s ^ length g"
proof -
  have e: "bev (padd (g @ [0]) (0 # g)) s w = (s + w) * bev g s w"
    by (simp add: bev_padd bev_snoc algebra_simps)
  have "length (padd (g @ [0]) (0 # g)) = Suc (length g)" by simp
  then obtain y r where yr: "padd (g @ [0]) (0 # g) = y # r" and lr: "length r = length g"
    by (cases "padd (g @ [0]) (0 # g)") auto
  have 1: "padd [c] (padd (g @ [0]) (0 # g)) = (c + y) # r" by (simp add: yr)
  have 2: "bev (y # r) s w = (s + w) * bev g s w" using e by (simp only: yr)
  have 3: "bev ((c + y) # r) s w = c * s ^ length g + bev (y # r) s w"
    by (simp add: lr algebra_simps)
  show ?thesis unfolding 1 3 2 by simp
qed

lemma bev_tsh: "bev (tsh g p) t (1 - t) = bev g t (1 - t) + t ^ length g * pev p t"
proof (induction p arbitrary: g)
  case Nil
  show ?case by simp
next
  case (Cons c p)
  have "length (padd [c] (padd (g @ [0]) (0 # g))) = Suc (length g)" by simp
  then show ?case by (simp add: Cons.IH bev_step algebra_simps)
qed

definition pos1 :: "real list \<Rightarrow> bool"
  where "pos1 p = (p \<noteq> [] \<and> list_all (\<lambda>x. 0 < x) (tsh [] p))"

lemma pos1_sound:
  assumes "pos1 p" "0 \<le> t" "t \<le> 1"
  shows "0 < pev p t"
proof -
  from assms(1) have ne: "p \<noteq> []" and g: "list_all (\<lambda>x. 0 < x) (tsh [] p)"
    by (simp_all add: pos1_def)
  have "length (tsh [] p) \<noteq> 0" using ne by simp
  then have "tsh [] p \<noteq> []" by (simp del: length_tsh)
  then have "0 < bev (tsh [] p) t (1 - t)"
    by (rule bev_pos[OF _ g]) (use assms(2,3) in simp_all)
  then show ?thesis by (simp add: bev_tsh)
qed

text \<open>Where the coefficients are not all positive the interval is halved.\<close>

fun pos01 :: "nat \<Rightarrow> real list \<Rightarrow> bool" where
  "pos01 0 p = pos1 p"
| "pos01 (Suc d) p = (pos1 p \<or> (pos01 d (pcomp p [0, 1 / 2]) \<and> pos01 d (pcomp p [1 / 2, 1 / 2])))"

lemma pos01_sound: "pos01 d p \<Longrightarrow> 0 \<le> t \<Longrightarrow> t \<le> 1 \<Longrightarrow> 0 < pev p t"
proof (induction d arbitrary: p t)
  case 0
  then show ?case by (simp add: pos1_sound)
next
  case (Suc d)
  show ?case
  proof (cases "pos1 p")
    case True
    then show ?thesis using Suc.prems by (simp add: pos1_sound)
  next
    case False
    with Suc.prems(1) have h: "pos01 d (pcomp p [0, 1 / 2])" "pos01 d (pcomp p [1 / 2, 1 / 2])"
      by simp_all
    show ?thesis
    proof (cases "t \<le> 1 / 2")
      case True
      have "0 < pev (pcomp p [0, 1 / 2]) (2 * t)"
        by (rule Suc.IH[OF h(1)]) (use True Suc.prems in auto)
      then show ?thesis by simp
    next
      case False
      have "0 < pev (pcomp p [1 / 2, 1 / 2]) (2 * t - 1)"
        by (rule Suc.IH[OF h(2)]) (use False Suc.prems in auto)
      moreover have "1 / 2 + (2 * t - 1) * (1 / 2) = t" by (simp add: algebra_simps)
      ultimately show ?thesis by simp
    qed
  qed
qed

text \<open>On an interval $[lo, hi]$, and the negative sign.\<close>

definition pos_on :: "nat \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "pos_on d p lo hi = (lo < hi \<and> pos01 d (pcomp p [lo, hi - lo]))"

lemma pos_on_sound:
  assumes "pos_on d p lo hi" "lo \<le> x" "x \<le> hi"
  shows "0 < pev p x"
proof -
  from assms(1) have lt: "lo < hi" and c: "pos01 d (pcomp p [lo, hi - lo])"
    by (simp_all add: pos_on_def)
  define s where "s = (x - lo) / (hi - lo)"
  have s: "0 \<le> s" "s \<le> 1" using lt assms(2,3) by (simp_all add: s_def)
  have "lo + s * (hi - lo) = x" using lt by (simp add: s_def)
  moreover have "0 < pev (pcomp p [lo, hi - lo]) s" by (rule pos01_sound[OF c s])
  ultimately show ?thesis by simp
qed

definition neg_on :: "nat \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where "neg_on d p lo hi = pos_on d (smul (- 1) p) lo hi"

lemma neg_on_sound:
  assumes "neg_on d p lo hi" "lo \<le> x" "x \<le> hi"
  shows "pev p x < 0"
  using pos_on_sound[OF assms(1)[unfolded neg_on_def] assms(2,3)] by simp


section \<open>The unit interval itself\<close>

text \<open>
  Composing with the identity returns the same list, so on $[0, 1]$ the test
  can be run on the polynomial as it is.
\<close>

lemma padd_Nil2 [simp]: "padd p [] = p"
  by (cases p) simp_all

lemma padd_zero: "length p \<le> length q \<Longrightarrow> padd (smul 0 p) q = q"
  by (induction p q rule: padd.induct) (simp_all add: smul_def)

lemma pmul_X: "p \<noteq> [] \<Longrightarrow> pmul [0, 1] p = 0 # p"
proof (cases p)
  case Nil
  then show "p \<noteq> [] \<Longrightarrow> ?thesis" by simp
next
  case (Cons x r)
  have one: "pmul [1] (x # r) = x # r" by (simp add: smul_def)
  have "padd (smul 0 (x # r)) (0 # x # r) = 0 # x # r" by (rule padd_zero) simp
  then show ?thesis using one Cons by simp
qed

lemma pcomp_id [simp]: "pcomp p [0, 1] = p"
proof (induction p)
  case Nil
  show ?case by simp
next
  case (Cons c p)
  show ?case
  proof (cases "p = []")
    case True
    then show ?thesis by simp
  next
    case False
    then show ?thesis using Cons.IH by (simp add: pmul_X)
  qed
qed

lemma pos_on_unit: "pos_on d p 0 1 = pos01 d p"
  by (simp add: pos_on_def)

lemma smul_smul: "smul a (smul b p) = smul (a * b) p"
  by (simp add: smul_def)

end
