theory Stable_Fences
  imports Stable_Transport Spong_Fence_Witness.Fast_Sign
begin

datatype ascent_cell = ACell real real "real list" "real list" real real

type_synonym ascent_rung = "real \<times> real \<times> real"

definition rung_contains :: "ascent_rung \<Rightarrow> tail_point \<Rightarrow> bool" where
  "rung_contains R z = (case R of (x,l,u) \<Rightarrow> fst z = x \<and> l \<le> snd z \<and> snd z \<le> u)"

definition rung_subset :: "ascent_rung \<Rightarrow> ascent_rung \<Rightarrow> bool" where
  "rung_subset R S = (case (R,S) of ((x,l,u),(y,v,w)) \<Rightarrow> x=y \<and> v \<le> l \<and> u \<le> w)"

lemma rung_subset_sound:
  "rung_subset R S \<Longrightarrow> rung_contains R z \<Longrightarrow> rung_contains S z"
  by (auto simp: rung_subset_def rung_contains_def split: prod.splits)

fun cell_in where
  "cell_in (ACell x h lo hi l u) = (x,pev lo 0,pev hi 0)"

fun cell_out where
  "cell_out (ACell x h lo hi l u) = (x+h,pev lo 1,pev hi 1)"

fun quadratic_controls where
  "quadratic_controls [a,b,c] = [a,a+b/2,a+b+c]"
| "quadratic_controls _ = []"

definition control_range where
  "control_range p l u = (length p = 3 \<and> list_all (\<lambda>v. l \<le> v \<and> v \<le> u) (quadratic_controls p))"

lemma control_range_sound:
  assumes ok: "control_range p l u" and s: "0 \<le> s" "s \<le> 1"
  shows "l \<le> pev p s" "pev p s \<le> u"
proof -
  from ok have "length p = Suc (Suc (Suc 0))" by (simp add: control_range_def)
  then obtain a b c where p: "p = [a,b,c]" unfolding length_Suc_conv by auto
  have v: "l \<le> a" "a \<le> u" "l \<le> a+b/2" "a+b/2 \<le> u" "l \<le> a+b+c" "a+b+c \<le> u"
    using ok p by (simp_all add: control_range_def)
  let ?r = "(1-s)^2" let ?t = "2 * s * (1-s)" let ?q = "s^2"
  have r: "0 \<le> ?r" and t: "0 \<le> ?t" and q: "0 \<le> ?q"
    using s by (auto intro: mult_nonneg_nonneg)
  have add: "?r+?t+?q = 1" by (simp add: power2_eq_square algebra_simps)
  have ev: "pev p s = ?r * a + ?t * (a+b/2) + ?q * (a+b+c)"
    unfolding p by (simp add: power2_eq_square algebra_simps)
  have "?r * l + ?t * l + ?q * l \<le> pev p s"
    unfolding ev by (intro add_mono mult_left_mono v r t q)
  then show "l \<le> pev p s" by (simp add: distrib_right[symmetric] add)
  have "pev p s \<le> ?r * u + ?t * u + ?q * u"
    unfolding ev by (intro add_mono mult_left_mono v r t q)
  then show "pev p s \<le> u" by (simp add: distrib_right[symmetric] add)
qed

definition affine_sign where
  "affine_sign d p l u =
    (l < u \<and> (case (scaled_encode p, scaled_encode [l,u-l]) of
       (Some P,Some I) \<Rightarrow> integer_pos01 d (scaled_comp P I)
     | _ \<Rightarrow> pos01 d (pcomp p [l,u-l])))"

lemma affine_sign_eq: "affine_sign d p l u = pos_on d p l u"
proof -
  have "integer_pos01 d (scaled_comp P I) = pos01 d (pcomp p [l,u-l])"
    if "scaled_encode p = Some P" "scaled_encode [l,u-l] = Some I" for P I
  proof -
    from scaled_encode_sound[OF that(1)] scaled_encode_sound[OF that(2)]
    have P: "0 < fst P" "scaled_decode P = p" and I: "0 < fst I" "scaled_decode I = [l,u-l]" by auto
    have pos: "0 < fst (scaled_comp P I)" using P(1) I(1) by (simp add: mult_pos_pos)
    have nz: "fst P \<noteq> 0" "fst I \<noteq> 0" using P(1) I(1) by auto
    show ?thesis by (simp add: integer_pos01_eq[OF pos] scaled_comp_decode[OF nz(2)] P(2) I(2))
  qed
  then show ?thesis by (auto simp: affine_sign_def pos_on_def split: option.splits)
qed

fun ascent_cell_ok where
  "ascent_cell_ok A B (ACell x h lo hi l u) = (0 < h \<and> l < u \<and>
    control_range lo l u \<and> control_range hi l u \<and> affine_sign 10 (smul (-1) A) l u \<and>
    affine_sign 10 (fa_p A B [x] [0,1]) l u \<and>
    cross_pos01 10 A B [x,h] lo 1 \<and> cross_pos01 10 A B [x,h] hi (-1))"

fun ascent_cells_ok where
  "ascent_cells_ok A B R [] S = rung_subset R S"
| "ascent_cells_ok A B R (C # cs) S =
    (rung_subset R (cell_in C) \<and> ascent_cell_ok A B C \<and> ascent_cells_ok A B (cell_out C) cs S)"

lemma ascent_cells_append:
  assumes "ascent_cells_ok A B R cs S" "ascent_cells_ok A B S ds U"
  shows "ascent_cells_ok A B R (cs @ ds) U"
  using assms
proof (induction cs arbitrary: R)
  case Nil
  then show ?case by (cases ds) (auto simp: rung_subset_def split: prod.splits)
next
  case Cons then show ?case by auto
qed

context model
begin

definition rung_reaches where
  "rung_reaches R S \<longleftrightarrow> (\<forall>z. rung_contains R z \<longrightarrow>
    (\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 z \<and> rung_contains S (gradient.flow 0 z T)))"

lemma ascent_flow_compose:
  assumes t: "t \<in> gradient.existence_ivl 0 z"
    and s: "s \<in> gradient.existence_ivl 0 (gradient.flow 0 z t)"
  shows "t+s \<in> gradient.existence_ivl 0 z"
    "gradient.flow 0 z (t+s) = gradient.flow 0 (gradient.flow 0 z t) s"
proof -
  let ?p = "gradient.flow 0 z t"
  have m: "s + t \<in> gradient.existence_ivl t ?p"
    by (rule gradient.mem_existence_ivl_shift_autonomous2) (use s in simp_all)
  show "t+s \<in> gradient.existence_ivl 0 z" by (rule gradient.existence_ivl_trans[OF t m])
  have "gradient.flow t ?p (t+s) = gradient.flow 0 ?p s"
    using gradient.flow_shift_autonomous1[OF m] by (simp add: add.commute)
  then show "gradient.flow 0 z (t+s) = gradient.flow 0 ?p s"
    using gradient.flow_trans[OF t m] by simp
qed

lemma rung_reaches_trans:
  assumes r: "rung_reaches R S" "rung_reaches S W"
  shows "rung_reaches R W"
  unfolding rung_reaches_def
proof (intro allI impI)
  fix z assume z: "rung_contains R z"
  from r(1) z obtain t where t: "0 \<le> t" "t \<in> gradient.existence_ivl 0 z"
    "rung_contains S (gradient.flow 0 z t)" unfolding rung_reaches_def by blast
  from r(2) t(3) obtain s where s: "0 \<le> s" "s \<in> gradient.existence_ivl 0 (gradient.flow 0 z t)"
    "rung_contains W (gradient.flow 0 (gradient.flow 0 z t) s)"
    unfolding rung_reaches_def by blast
  show "\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 z \<and> rung_contains W (gradient.flow 0 z T)"
    by (intro exI[of _ "t+s"]) (use ascent_flow_compose[OF t(2) s(2)] t s in auto)
qed

lemma rung_subset_reaches: "rung_subset R S \<Longrightarrow> rung_reaches R S"
  unfolding rung_reaches_def
  by (intro allI impI exI[of _ 0]) (simp add: rung_subset_sound gradient.existence_ivl_initial_time)

lemma checked_ascent_cell:
  assumes ok: "ascent_cell_ok pA pB cell"
  shows "rung_reaches (cell_in cell) (cell_out cell)"
proof -
  obtain x h lo hi l u where cell: "cell = ACell x h lo hi l u" by (cases cell) auto
  from ok have w: "0 < h" and l: "l < u" and box: "control_range lo l u" "control_range hi l u"
    and a: "neg_on 10 pA l u" "pos_on 10 (fa_p pA pB [x] [0,1]) l u"
    and cross: "pos01 10 (crs_p pA pB [x,h] lo)" "pos01 10 (smul (-1) (crs_p pA pB [x,h] hi))"
    by (simp_all add: cell cross_pos01_eq affine_sign_eq neg_on_def smul_def)
  let ?K = "{x..x+h} \<times> {l..u}"
  have K: "compact ?K" by (intro compact_Times compact_Icc)
  have ne: "?K \<noteq> {}" using w l by auto
  have leaves: "z \<in> ?K" if "strip_state x h lo hi z" for z
  proof -
    from that obtain s where s: "0 \<le> s" "s \<le> 1" "fst z = x+h * s"
      "pev lo s \<le> snd z" "snd z \<le> pev hi s" by auto
    have "0 \<le> h * s" "h * s \<le> h" using w s mult_left_mono[of s 1 h] by auto
    then show ?thesis using control_range_sound[OF box(1) s(1,2)]
      control_range_sound[OF box(2) s(1,2)] s by (auto simp: mem_Times_iff intro: order_trans)
  qed
  have pos: "0 < Fa (fst z) (snd z)" if "z \<in> ?K" for z
  proof -
    have z: "x \<le> fst z" "l \<le> snd z" "snd z \<le> u" using that by auto
    from pos_on_sound[OF a(2) z(2,3)] have f: "0 < Fa x (snd z)" by (simp add: fa_ev)
    have "fst z * pev pA (snd z) \<le> x * pev pA (snd z)"
      by (rule mult_right_mono_neg[OF z(1) less_imp_le[OF neg_on_sound[OF a(1) z(2,3)]]])
    with f show ?thesis unfolding Fa_def by linarith
  qed
  have cont: "continuous_on ?K (\<lambda>z. Fa (fst z) (snd z))"
    unfolding Fa_def by (intro continuous_intros)
  from continuous_attains_inf[OF K ne cont] obtain z where z:
    "z \<in> ?K" "\<And>p. p \<in> ?K \<Longrightarrow> Fa (fst z) (snd z) \<le> Fa (fst p) (snd p)" by blast
  let ?c = "Fa (fst z) (snd z)"
  have c: "0 < ?c" by (rule pos[OF z(1)])
  have speed: "?c \<le> Fa p q" if "strip_state x h lo hi (p,q)" for p q
    using z(2)[OF leaves[OF that]] by simp
  have walls: "0 < h * Fb (x+h * s) (pev lo s) - pev (pder lo) s * Fa (x+h * s) (pev lo s)"
    "h * Fb (x+h * s) (pev hi s) - pev (pder hi) s * Fa (x+h * s) (pev hi s) < 0"
    if "s \<in> {0..1}" for s
    using pos01_sound[OF cross(1), of s] pos01_sound[OF cross(2), of s] that
    by (simp_all add: crs_ev algebra_simps)
  show ?thesis unfolding rung_reaches_def
  proof (intro allI impI)
    fix p assume p: "rung_contains (cell_in cell) p"
    then have entry: "fst p = x" "pev lo 0 \<le> snd p" "snd p \<le> pev hi 0"
      by (simp_all add: cell rung_contains_def)
    from positive_strip_exit[OF w c K leaves speed walls(1) walls(2) entry] obtain T where T:
      "0 \<le> T" "T \<in> gradient.existence_ivl 0 p" "fst (gradient.flow 0 p T) = x+h"
      "\<forall>t\<in>{0..T}. strip_state x h lo hi (gradient.flow 0 p t)" by blast
    have st: "strip_state x h lo hi (gradient.flow 0 p T)" using T(1,4) by simp
    from st obtain s where s: "s \<in> {0..1}" "fst (gradient.flow 0 p T) = x + h * s"
      "pev lo s \<le> snd (gradient.flow 0 p T)" "snd (gradient.flow 0 p T) \<le> pev hi s" by blast
    have "h * 1 = h * s" using s(2) T(3) by simp
    then have "s = 1" using w by simp
    with T s show "\<exists>T\<ge>0. T \<in> gradient.existence_ivl 0 p \<and> rung_contains (cell_out cell) (gradient.flow 0 p T)"
      by (intro exI[of _ T]) (simp add: cell rung_contains_def)
  qed
qed

theorem checked_ascent_cells:
  "ascent_cells_ok pA pB R cs S \<Longrightarrow> rung_reaches R S"
proof (induction cs arbitrary: R)
  case Nil then show ?case by (simp add: rung_subset_reaches)
next
  case (Cons cell cs)
  then have inC: "rung_subset R (cell_in cell)" and ok: "ascent_cell_ok pA pB cell"
    and rest: "ascent_cells_ok pA pB (cell_out cell) cs S" by simp_all
  show ?case by (rule rung_reaches_trans[OF rung_subset_reaches[OF inC]
      rung_reaches_trans[OF checked_ascent_cell[OF ok] Cons.IH[OF rest]]])
qed

end

end
