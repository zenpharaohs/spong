theory Morse
  imports Graph_Cell
begin

section \<open>Critical points of the polynomial loss\<close>

context model
begin

lemma backbone_loss:
  assumes "pev pA b \<noteq> 0"
  shows "L a b = C - (pev pB b)^2 / pev pA b + pev pA b * (a - a_star b)^2"
  using assms unfolding L_def a_star_def by (simp add: field_simps power2_eq_square)

lemma backbone_derivative:
  assumes "pev pA b \<noteq> 0"
  shows "((\<lambda>x. C - (pev pB x)^2 / pev pA x) has_real_derivative
    pev (bn_p pA pB) b / (pev pA b)^2) (at b)"
  using assms by (auto intro!: derivative_eq_intros pev_pder
      simp: bn_p_def field_simps power2_eq_square)

lemma critical_iff:
  assumes nz: "pev pA b \<noteq> 0"
  shows "(Fa a b = 0 \<and> Fb a b = 0) \<longleftrightarrow> a = a_star b \<and> pev (bn_p pA pB) b = 0"
proof -
  have fa: "Fa a b = 0 \<longleftrightarrow> a = a_star b"
    using nz by (auto simp: Fa_def a_star_def eq_divide_eq)
  have fb: "Fb (a_star b) b * (pev pA b)^2 = - pev (bn_p pA pB) b"
    using nz unfolding Fb_def a_star_def bn_p_def by (simp add: field_simps power2_eq_square)
  show ?thesis using fa fb nz by fastforce
qed

definition hessian_det where
  "hessian_det a b = 2 * pev pA b * (a^2 * pev (pder (pder pA)) b -
    2 * a * pev (pder (pder pB)) b) - (2 * a * pev (pder pA) b - 2 * pev (pder pB) b)^2"

lemma hessian_det_derivative:
  assumes nz: "pev pA b \<noteq> 0" and root: "pev (bn_p pA pB) b = 0"
  shows "hessian_det (a_star b) b = 2 * pev (pder (bn_p pA pB)) b / pev pA b"
proof -
  let ?A = "pev pA"
  let ?B = "pev pB"
  let ?A' = "pev (pder pA)"
  let ?B' = "pev (pder pB)"
  let ?A'' = "pev (pder (pder pA))"
  let ?B'' = "pev (pder (pder pB))"
  have d: "(pev (bn_p pA pB) has_real_derivative
      ?B b ^ 2 * ?A'' b - 2 * ?A b * (?B' b ^ 2 + ?B b * ?B'' b)) (at b)"
  proof -
    have eq: "pev (bn_p pA pB) = (\<lambda>x. ?B x * (?A' x * ?B x - 2 * (?B' x * ?A x)))"
      by (rule ext) (simp add: bn_p_def)
    show ?thesis unfolding eq
      by (auto intro!: derivative_eq_intros pev_pder simp: algebra_simps power2_eq_square)
  qed
  have D: "pev (pder (bn_p pA pB)) b =
      ?B b ^ 2 * ?A'' b - 2 * ?A b * (?B' b ^ 2 + ?B b * ?B'' b)"
    by (rule DERIV_unique[OF pev_pder d])
  have identity: "hessian_det (a_star b) b * ?A b ^ 2 =
      2 * ?A b * pev (pder (bn_p pA pB)) b - 4 * ?A' b * pev (bn_p pA pB) b"
    using nz unfolding hessian_det_def a_star_def D
    unfolding bn_p_def
    by (simp add: field_simps power2_eq_square)
  show ?thesis using identity root nz by (simp add: field_simps power2_eq_square)
qed

text \<open>
  The first diagonal entry of the loss Hessian is $2A$. With $A>0$,
  a positive determinant gives a positive definite Hessian (minimum type);
  a negative determinant gives an indefinite Hessian (saddle type).
\<close>

definition hessian_form where
  "hessian_form a b v w =
    2 * pev pA b * v^2 +
    2 * (2 * a * pev (pder pA) b - 2 * pev (pder pB) b) * v*w +
    (a^2 * pev (pder (pder pA)) b - 2 * a * pev (pder (pder pB)) b) * w^2"

lemma pev_affine_derivative:
  "((\<lambda>t. pev p (b + t*w)) has_real_derivative pev (pder p) (b + t*w) * w) (at t)"
proof -
  have "((\<lambda>t. b + t*w) has_real_derivative w) (at t)"
    by (auto intro!: derivative_eq_intros)
  then show ?thesis by (rule DERIV_chain2[OF pev_pder])
qed

lemma loss_line_derivative:
  "((\<lambda>t. L (a + t*v) (b + t*w)) has_real_derivative
    - v * Fa (a + t*v) (b + t*w) - w * Fb (a + t*v) (b + t*w)) (at t)"
  by (auto intro!: derivative_eq_intros pev_affine_derivative simp: L_def Fa_def Fb_def algebra_simps power2_eq_square)

lemma loss_line_second_derivative:
  "((\<lambda>t. - v * Fa (a + t*v) (b + t*w) - w * Fb (a + t*v) (b + t*w))
    has_real_derivative hessian_form a b v w) (at 0)"
  by (auto intro!: derivative_eq_intros pev_affine_derivative simp: Fa_def Fb_def hessian_form_def algebra_simps power2_eq_square)

lemma hessian_form_square:
  assumes "pev pA b \<noteq> 0"
  shows "hessian_form a b v w =
    2 * pev pA b * (v + (2 * a * pev (pder pA) b - 2 * pev (pder pB) b) * w / (2 * pev pA b))^2 +
    hessian_det a b * w^2 / (2 * pev pA b)"
  using assms by (simp add: hessian_form_def hessian_det_def field_simps power2_eq_square)

lemma hessian_positive_definite:
  assumes A: "0 < pev pA b" and det: "0 < hessian_det a b" and v: "v \<noteq> 0 \<or> w \<noteq> 0"
  shows "0 < hessian_form a b v w"
proof (cases "w = 0")
  case True
  with A v show ?thesis by (simp add: hessian_form_def)
next
  case False
  have nz: "pev pA b \<noteq> 0" using A by simp
  have first: "0 \<le> 2 * pev pA b *
      (v + (2 * a * pev (pder pA) b - 2 * pev (pder pB) b) * w / (2 * pev pA b))^2"
    using A by simp
  have second: "0 < hessian_det a b * w^2 / (2 * pev pA b)"
    using A det False by simp
  show ?thesis unfolding hessian_form_square[OF nz]
    by (rule add_nonneg_pos[OF first second])
qed

lemma hessian_indefinite:
  assumes A: "0 < pev pA b" and det: "hessian_det a b < 0"
  shows "0 < hessian_form a b 1 0" "\<exists>v w. hessian_form a b v w < 0"
proof -
  show "0 < hessian_form a b 1 0" using A by (simp add: hessian_form_def)
  have nz: "pev pA b \<noteq> 0" using A by simp
  have "hessian_form a b
      (- ((2 * a * pev (pder pA) b - 2 * pev (pder pB) b) / (2 * pev pA b))) 1 < 0"
    using A det unfolding hessian_form_square[OF nz] by (simp add: divide_neg_pos)
  then show "\<exists>v w. hessian_form a b v w < 0" by blast
qed

definition morse_loss where
  "morse_loss \<longleftrightarrow> (\<forall>a b. Fa a b = 0 \<and> Fb a b = 0 \<longrightarrow> hessian_det a b \<noteq> 0)"

theorem morse_iff_simple:
  assumes positive: "\<And>b. 0 < pev pA b"
  shows "morse_loss \<longleftrightarrow>
    (\<forall>b. pev (bn_p pA pB) b = 0 \<longrightarrow> pev (pder (bn_p pA pB)) b \<noteq> 0)"
proof -
  have nz: "\<And>b. pev pA b \<noteq> 0" by (rule less_imp_neq[OF positive, symmetric])
  have crit: "\<And>a b. (Fa a b = 0 \<and> Fb a b = 0) \<longleftrightarrow>
    a = a_star b \<and> pev (bn_p pA pB) b = 0" by (rule critical_iff[OF nz])
  have det: "\<And>b. pev (bn_p pA pB) b = 0 \<Longrightarrow>
    hessian_det (a_star b) b \<noteq> 0 \<longleftrightarrow> pev (pder (bn_p pA pB)) b \<noteq> 0"
    using hessian_det_derivative[OF nz] nz by simp
  show ?thesis unfolding morse_loss_def crit using det by blast
qed

end

section \<open>An exact inventory by interval and tail witnesses\<close>

text \<open>
  Each finite interval excludes roots or isolates one simple root by opposite
  endpoint signs and a derivative of strict sign. The two tails use nonnegative
  coefficients in coordinates increasing outwards. The witnesses may come from
  any root finder.
\<close>

definition ray_pos where
  "ray_pos p x s = (case pcomp p [x,s] of [] \<Rightarrow> False |
    c # cs \<Rightarrow> 0 < c \<and> list_all (\<lambda>v. 0 \<le> v) cs)"

lemma pev_nonneg:
  "list_all (\<lambda>v. 0 \<le> v) p \<Longrightarrow> 0 \<le> t \<Longrightarrow> 0 \<le> pev p t"
  by (induction p) (auto intro: add_nonneg_nonneg mult_nonneg_nonneg)

lemma ray_pos_sound:
  assumes "ray_pos p x s" "0 \<le> t"
  shows "0 < pev p (x + s*t)"
proof -
  obtain c cs where eq: "pcomp p [x,s] = c # cs" and "0 < c"
    and "list_all (\<lambda>v. 0 \<le> v) cs"
    using assms(1) by (cases "pcomp p [x,s]") (auto simp: ray_pos_def)
  then have "0 < pev (pcomp p [x,s]) t"
    using pev_nonneg[of cs t] assms(2) by (simp add: add_pos_nonneg mult_nonneg_nonneg)
  then show ?thesis by (simp add: mult.commute)
qed

definition signed_pos where
  "signed_pos d p l r = (pos_on d p l r \<or> pos_on d (smul (-1) p) l r)"

lemma signed_pos_sound:
  "signed_pos d p l r \<Longrightarrow> l \<le> x \<Longrightarrow> x \<le> r \<Longrightarrow> pev p x \<noteq> 0"
  using pos_on_sound[of d p l r x] pos_on_sound[of d "smul (-1) p" l r x]
  by (auto simp: signed_pos_def)

definition signed_ray where
  "signed_ray p x s = (ray_pos p x s \<or> ray_pos (smul (-1) p) x s)"

lemma signed_ray_sound:
  "signed_ray p x s \<Longrightarrow> 0 \<le> t \<Longrightarrow> pev p (x + s*t) \<noteq> 0"
  using ray_pos_sound[of p x s t] ray_pos_sound[of "smul (-1) p" x s t]
  by (auto simp: signed_ray_def)

datatype morse_cell = Gap real | Root real bool

fun cell_end where
  "cell_end (Gap r) = r"
| "cell_end (Root r up) = r"

definition root_ok where
  "root_ok d p l r up =
    (let q = smul (if up then 1 else -1) p in
      pev q l < 0 \<and> 0 < pev q r \<and> pos_on d (pder q) l r)"

lemma pev_pder_smul:
  "pev (pder (smul s p)) x = s * pev (pder p) x"
proof -
  have eq: "pev (smul s p) = (\<lambda>x. s * pev p x)" by (rule ext) simp
  have "(pev (smul s p) has_real_derivative s * pev (pder p) x) (at x)"
    unfolding eq
    by (rule DERIV_cmult[OF pev_pder])
  then show ?thesis using pev_pder[of "smul s p" x] by (meson DERIV_unique)
qed

lemma root_ok_sound:
  assumes ok: "root_ok d p l r up" and lr: "l < r"
  shows "(\<exists>!x. l < x \<and> x < r \<and> pev p x = 0) \<and>
    (\<forall>x\<in>{l..r}. 0 < (if up then 1 else -1) * pev (pder p) x)"
proof -
  let ?s = "if up then 1 else -1"
  let ?q = "smul ?s p"
  from ok have ends: "pev ?q l < 0" "0 < pev ?q r"
    and dp: "pos_on d (pder ?q) l r" by (simp_all add: root_ok_def Let_def)
  have pos: "\<And>x. l \<le> x \<Longrightarrow> x \<le> r \<Longrightarrow> 0 < pev (pder ?q) x"
    by (rule pos_on_sound[OF dp])
  have cont: "\<forall>x. l \<le> x \<and> x \<le> r \<longrightarrow> isCont (pev ?q) x"
    using pev_pder DERIV_isCont by blast
  obtain x where x: "l \<le> x" "x \<le> r" "pev ?q x = 0"
    using IVT[of "pev ?q" l 0 r] lr ends cont by (force simp: less_imp_le)
  have mono: "\<And>y z. l \<le> y \<Longrightarrow> z \<le> r \<Longrightarrow> y < z \<Longrightarrow> pev ?q y < pev ?q z"
    by (rule DERIV_pos_imp_increasing) (use pos pev_pder in \<open>meson order_trans\<close>)+
  have zero: "\<And>y. pev ?q y = 0 \<longleftrightarrow> pev p y = 0"
    by (cases up) simp_all
  have x': "l < x" "x < r" using x ends by (auto simp: less_le)
  have "\<exists>!y. l < y \<and> y < r \<and> pev p y = 0"
  proof (rule ex1I[of _ x])
    show "l < x \<and> x < r \<and> pev p x = 0" using x x' zero by simp
    fix y assume y: "l < y \<and> y < r \<and> pev p y = 0"
    have "pev ?q y = 0" using y zero by simp
    then show "y = x" using mono[of y x] mono[of x y] x y by linarith
  qed
  then show ?thesis using pos by (auto simp: pev_pder_smul)
qed

fun cells_ok where
  "cells_ok d A p l [] = True"
| "cells_ok d A p l (c # cs) =
    (let r = cell_end c in l < r \<and> pos_on d A l r \<and>
      (case c of Gap _ \<Rightarrow> signed_pos d p l r | Root _ up \<Rightarrow> root_ok d p l r up) \<and>
      cells_ok d A p r cs)"

fun inventory_end where
  "inventory_end l [] = l"
| "inventory_end l (c # cs) = inventory_end (cell_end c) cs"

fun root_intervals where
  "root_intervals l [] = []"
| "root_intervals l (Gap r # cs) = root_intervals r cs"
| "root_intervals l (Root r up # cs) = (l,r,up) # root_intervals r cs"

definition inventory_ok where
  "inventory_ok d A B l cs =
    (let p = bn_p A B; r = inventory_end l cs in
      ray_pos A l (-1) \<and> ray_pos A r 1 \<and>
      signed_ray p l (-1) \<and> signed_ray p r 1 \<and> cells_ok d A p l cs)"

lemma cells_cover:
  assumes "cells_ok d A p l cs" "l \<le> x" "x \<le> inventory_end l cs" "cs \<noteq> []"
  shows "0 < pev A x \<and> (pev p x = 0 \<longrightarrow>
    (\<exists>(s,t,up)\<in>set (root_intervals l cs). s < x \<and> x < t))"
  using assms
proof (induction cs arbitrary: l)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  let ?r = "cell_end c"
  from Cons.prems have ok: "cells_ok d A p ?r cs" "pos_on d A l ?r"
    and lr: "l < ?r" and ck: "case c of Gap _ \<Rightarrow> signed_pos d p l ?r | Root _ up \<Rightarrow> root_ok d p l ?r up"
    by (simp_all add: Let_def)
  show ?case
  proof (cases "x \<le> ?r")
    case True
    have A: "0 < pev A x" using pos_on_sound[OF ok(2) Cons.prems(2) True] .
    show ?thesis
    proof (cases c)
      case (Gap r)
      then show ?thesis using A ck True Cons.prems(2) signed_pos_sound by auto
    next
      case (Root r up)
      then show ?thesis using A ck True Cons.prems(2)
        by (cases up) (auto simp: root_ok_def Let_def less_le)
    qed
  next
    case False
    then have ne: "cs \<noteq> []" using Cons.prems(3) by auto
    have "0 < pev A x \<and> (pev p x = 0 \<longrightarrow>
        (\<exists>(s,t,up)\<in>set (root_intervals ?r cs). s < x \<and> x < t))"
      using Cons.IH[OF ok(1) _ _ ne] False Cons.prems(3) by simp
    then show ?thesis by (cases c) auto
  qed
qed

lemma cells_roots:
  assumes "cells_ok d A p l cs" "(s,t,up) \<in> set (root_intervals l cs)"
  shows "(\<exists>!x. s < x \<and> x < t \<and> pev p x = 0) \<and>
    (\<forall>x\<in>{s..t}. 0 < (if up then 1 else -1) * pev (pder p) x)"
  using assms
proof (induction cs arbitrary: l)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  have rest: "cells_ok d A p (cell_end c) cs"
    using Cons.prems(1) by (simp add: Let_def)
  show ?case
  proof (cases "(s,t,up) \<in> set (root_intervals (cell_end c) cs)")
    case True
    show ?thesis by (rule Cons.IH[OF rest True])
  next
    case False
    then have "c = Root t up" "l = s"
      using Cons.prems(2) by (cases c; simp)+
    with Cons.prems(1) have "root_ok d p s t up" "s < t"
      by (simp_all add: Let_def)
    then show ?thesis by (rule root_ok_sound)
  qed
qed

theorem inventory_sound:
  assumes ok: "inventory_ok d A B l cs"
  shows "\<forall>x. 0 < pev A x"
    and "\<forall>x. pev (bn_p A B) x = 0 \<longrightarrow>
      (\<exists>(s,t,up)\<in>set (root_intervals l cs). s < x \<and> x < t)"
    and "\<And>s t up. (s,t,up) \<in> set (root_intervals l cs) \<Longrightarrow>
      (\<exists>!x. s < x \<and> x < t \<and> pev (bn_p A B) x = 0) \<and>
      (\<forall>x\<in>{s..t}. 0 < (if up then 1 else -1) * pev (pder (bn_p A B)) x)"
proof -
  let ?p = "bn_p A B"
  let ?r = "inventory_end l cs"
  from ok have rays: "ray_pos A l (-1)" "ray_pos A ?r 1"
    "signed_ray ?p l (-1)" "signed_ray ?p ?r 1"
    and cells: "cells_ok d A ?p l cs" by (simp_all add: inventory_ok_def Let_def)
  have covered: "\<And>x. 0 < pev A x \<and> (pev ?p x = 0 \<longrightarrow>
      (\<exists>(s,t,up)\<in>set (root_intervals l cs). s < x \<and> x < t))"
  proof -
    fix x
    show "0 < pev A x \<and> (pev ?p x = 0 \<longrightarrow>
        (\<exists>(s,t,up)\<in>set (root_intervals l cs). s < x \<and> x < t))"
    proof (cases "x \<le> l")
      case True
      then show ?thesis using ray_pos_sound[OF rays(1), of "l-x"]
        signed_ray_sound[OF rays(3), of "l-x"] by simp
    next
      case False
      then have l: "l < x" by simp
      show ?thesis
      proof (cases "?r \<le> x")
        case True
        then show ?thesis using ray_pos_sound[OF rays(2), of "x-?r"]
          signed_ray_sound[OF rays(4), of "x-?r"] by simp
      next
        case False
        with l have "cs \<noteq> []" by auto
        with False l show ?thesis by (intro cells_cover[OF cells]) auto
      qed
    qed
  qed
  then show "\<forall>x. 0 < pev A x" and "\<forall>x. pev ?p x = 0 \<longrightarrow>
      (\<exists>(s,t,up)\<in>set (root_intervals l cs). s < x \<and> x < t)" by blast+
  fix s t up
  assume "(s,t,up) \<in> set (root_intervals l cs)"
  then show "(\<exists>!x. s < x \<and> x < t \<and> pev ?p x = 0) \<and>
      (\<forall>x\<in>{s..t}. 0 < (if up then 1 else -1) * pev (pder ?p) x)"
    by (rule cells_roots[OF cells])
qed

context model
begin

theorem critical_inventory:
  assumes ok: "inventory_ok d pA pB l cs"
  shows "0 < pev pA b"
    and "(Fa a b = 0 \<and> Fb a b = 0) \<longrightarrow>
      (\<exists>(s,t,up)\<in>set (root_intervals l cs). s < b \<and> b < t)"
    and "(s,t,up) \<in> set (root_intervals l cs) \<Longrightarrow>
      (\<exists>!x. s < x \<and> x < t \<and> pev (bn_p pA pB) x = 0)"
    and "(s,t,up) \<in> set (root_intervals l cs) \<Longrightarrow> s < b \<Longrightarrow> b < t \<Longrightarrow>
      Fa a b = 0 \<Longrightarrow> Fb a b = 0 \<Longrightarrow>
      0 < (if up then 1 else -1) * hessian_det a b"
proof -
  have positive: "\<And>x. 0 < pev pA x" using inventory_sound(1)[OF ok] by blast
  then show "0 < pev pA b" .
  have crit: "(Fa a b = 0 \<and> Fb a b = 0) \<longleftrightarrow>
      a = a_star b \<and> pev (bn_p pA pB) b = 0"
    by (rule critical_iff[OF less_imp_neq[OF positive, symmetric]])
  then show "(Fa a b = 0 \<and> Fb a b = 0) \<longrightarrow>
      (\<exists>(s,t,up)\<in>set (root_intervals l cs). s < b \<and> b < t)"
    using inventory_sound(2)[OF ok] by blast
  assume member: "(s,t,up) \<in> set (root_intervals l cs)"
  from inventory_sound(3)[OF ok member] show
    "\<exists>!x. s < x \<and> x < t \<and> pev (bn_p pA pB) x = 0" by blast
  assume "s < b" "b < t" "Fa a b = 0" "Fb a b = 0"
  with crit have aa: "a = a_star b" and z: "pev (bn_p pA pB) b = 0" by blast+
  have sign: "0 < (if up then 1 else -1) * pev (pder (bn_p pA pB)) b"
    using inventory_sound(3)[OF ok member] \<open>s < b\<close> \<open>b < t\<close> by auto
  have det: "hessian_det a b = 2 * pev (pder (bn_p pA pB)) b / pev pA b"
    unfolding aa by (rule hessian_det_derivative[OF less_imp_neq[OF positive, symmetric] z])
  show "0 < (if up then 1 else -1) * hessian_det a b"
    using positive[of b] sign by (simp add: det field_simps)
qed

corollary inventory_hessian_type:
  assumes ok: "inventory_ok d pA pB l cs"
    and member: "(s,t,up) \<in> set (root_intervals l cs)"
    and point: "s < b" "b < t" "Fa a b = 0" "Fb a b = 0"
  shows "if up then (\<forall>v w. v \<noteq> 0 \<or> w \<noteq> 0 \<longrightarrow> 0 < hessian_form a b v w)
    else 0 < hessian_form a b 1 0 \<and> (\<exists>v w. hessian_form a b v w < 0)"
  using critical_inventory(4)[OF ok member point] critical_inventory(1)[OF ok, of b]
  by (cases up) (auto intro: hessian_positive_definite hessian_indefinite)

corollary inventory_morse:
  assumes ok: "inventory_ok d pA pB l cs"
  shows morse_loss
proof (subst morse_iff_simple)
  fix b show "0 < pev pA b" by (rule critical_inventory(1)[OF ok])
next
  show "\<forall>b. pev (bn_p pA pB) b = 0 \<longrightarrow> pev (pder (bn_p pA pB)) b \<noteq> 0"
  proof (intro allI impI)
    fix b assume root: "pev (bn_p pA pB) b = 0"
    obtain s t up where member: "(s,t,up) \<in> set (root_intervals l cs)" and "s < b" "b < t"
      using inventory_sound(2)[OF ok] root by fastforce
    have sign: "0 < (if up then 1 else -1) * pev (pder (bn_p pA pB)) b"
      using inventory_sound(3)[OF ok member] \<open>s < b\<close> \<open>b < t\<close> by auto
    then show "pev (pder (bn_p pA pB)) b \<noteq> 0" by auto
  qed
qed

corollary inventory_unique_critical:
  assumes ok: "inventory_ok d pA pB l cs" and member: "(s,t,up) \<in> set (root_intervals l cs)"
  shows "\<exists>!z. s < snd z \<and> snd z < t \<and> Fa (fst z) (snd z) = 0 \<and> Fb (fst z) (snd z) = 0"
proof -
  have crit: "\<And>a b. (Fa a b = 0 \<and> Fb a b = 0) \<longleftrightarrow>
      a = a_star b \<and> pev (bn_p pA pB) b = 0"
    by (rule critical_iff[OF less_imp_neq[OF critical_inventory(1)[OF ok], symmetric]])
  obtain b where b: "s < b \<and> b < t \<and> pev (bn_p pA pB) b = 0"
    and unique: "\<And>x. s < x \<and> x < t \<and> pev (bn_p pA pB) x = 0 \<Longrightarrow> x = b"
    using critical_inventory(3)[OF ok member] by blast
  show ?thesis
  proof (rule ex1I[of _ "(a_star b,b)"])
    show "s < snd (a_star b,b) \<and> snd (a_star b,b) < t \<and>
      Fa (fst (a_star b,b)) (snd (a_star b,b)) = 0 \<and> Fb (fst (a_star b,b)) (snd (a_star b,b)) = 0"
      using b by (simp add: crit)
    fix z assume hz: "s < snd z \<and> snd z < t \<and> Fa (fst z) (snd z) = 0 \<and> Fb (fst z) (snd z) = 0"
    have "snd z = b" using hz unfolding crit by (intro unique) auto
    moreover have "fst z = a_star (snd z)" using hz unfolding crit by blast
    ultimately show "z = (a_star b,b)" by (cases z) simp
  qed
qed

end

end
