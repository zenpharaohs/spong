theory Mixed_Connection
  imports Mixed_Launch
begin

type_synonym mx_box = "real \<times> real \<times> real \<times> real"

definition mx_capture_walls :: "real list \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> real \<Rightarrow> mx_box \<Rightarrow> bool" where
  "mx_capture_walls A B C level bounds =
    (case bounds of (al,ah,bl,bh) \<Rightarrow>
      0 < (C - level) * pev A bl - (pev B bl)^2 \<and>
      0 < (C - level) * pev A bh - (pev B bh)^2 \<and>
      pos_on 12 (psub (lev_p C A B [al] [0,1]) [level]) bl bh \<and>
      pos_on 12 (psub (lev_p C A B [ah] [0,1]) [level]) bl bh)"

definition mx_capture_rung where
  "mx_capture_rung A B C level bounds R =
    (case bounds of (al,ah,bl,bh) \<Rightarrow>
      (let P = fst R; Q = snd R in
        list_all (\<lambda>z. al < fst z \<and> fst z < ah \<and> bl < snd z \<and> snd z < bh) [P,Q] \<and>
        pos01 12 (psub [level] (lev_p C A B [fst P,fst Q - fst P] [snd P,snd Q - snd P]))))"

definition mx_only_root ::
  "(real \<times> real \<times> bool) list \<Rightarrow> (real \<times> real \<times> bool) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool"
  where
  "mx_only_root roots chosen l u =
    list_all (\<lambda>(x,y,m). (x,y,m) = chosen \<or> y \<le> l \<or> u \<le> x) roots"

lemma mx_only_root_sound:
  assumes "mx_only_root roots chosen l u" "(x,y,m) \<in> set roots" "x < b" "b < y" "l \<le> b" "b \<le> u"
  shows "(x,y,m) = chosen"
proof -
  from assms(1) have "\<forall>z\<in>set roots. case z of (x,y,m) \<Rightarrow> (x,y,m) = chosen \<or> y \<le> l \<or> u \<le> x"
    by (simp add: mx_only_root_def list_all_iff)
  from bspec[OF this assms(2)] assms(3 - 6) show ?thesis by (auto; linarith)
qed

abbreviation "mx_floor A B C \<equiv> psub (smul (C + 1) A) (pmul B B)"

definition mx_floor_ok where
  "mx_floor_ok A B C l u =
    (ray_pos (mx_floor A B C) l (-1) \<and> pos_on 12 (mx_floor A B C) l u \<and>
     ray_pos (mx_floor A B C) u 1)"

definition mx_rung_mid where
  "mx_rung_mid R = edge_point (fst R) (snd R) (1 / 2)"

fun mx_partition where
  "mx_partition 0 R = [R]"
| "mx_partition (Suc d) R =
    mx_partition d (fst R,mx_rung_mid R) @ mx_partition d (mx_rung_mid R,snd R)"

lemma mx_half_rung:
  assumes "mx_on_rung R z"
  shows "mx_on_rung (fst R,mx_rung_mid R) z \<or> mx_on_rung (mx_rung_mid R,snd R) z"
proof -
  from assms obtain r where r: "0 \<le> r" "r \<le> 1" "z = edge_point (fst R) (snd R) r"
    by (auto simp: mx_on_rung_def)
  show ?thesis
  proof (cases "r \<le> 1 / 2")
    case True
    have "z = edge_point (fst R) (mx_rung_mid R) (2 * r)"
      unfolding r(3) by (simp add: mx_rung_mid_def edge_point_def algebra_simps divide_simps)
    moreover have "2 * r \<in> {0..1}" using True r by simp
    ultimately show ?thesis unfolding mx_on_rung_def by force
  next
    case False
    have "z = edge_point (mx_rung_mid R) (snd R) (2 * r - 1)"
      unfolding r(3) by (simp add: mx_rung_mid_def edge_point_def algebra_simps divide_simps)
    moreover have "2 * r - 1 \<in> {0..1}" using False r by auto
    ultimately show ?thesis unfolding mx_on_rung_def by force
  qed
qed

lemma mx_partition_covers:
  "mx_on_rung R z \<Longrightarrow> \<exists>S\<in>set (mx_partition d R). mx_on_rung S z"
proof (induction d arbitrary: R)
  case 0 then show ?case by simp
next
  case (Suc d)
  from mx_half_rung[OF Suc.prems] Suc.IH[of "(fst R,mx_rung_mid R)"]
    Suc.IH[of "(mx_rung_mid R,snd R)"] show ?case by auto
qed

definition mx_split_ok where
  "mx_split_ok A B C level bounds d R tails =
    list_all2 (\<lambda>S Fs. mx_chain_ok A B S Fs \<and>
        mx_capture_rung A B C level bounds (mx_chain_out S Fs)) (mx_partition d R) tails"

context model
begin

lemma mx_loss_floor:
  assumes ok: "mx_floor_ok pA pB C l u" and A: "0 < pev pA b"
  shows "-1 \<le> L a b"
proof -
  from ok have ck: "ray_pos (mx_floor pA pB C) l (-1)" "pos_on 12 (mx_floor pA pB C) l u"
    "ray_pos (mx_floor pA pB C) u 1" by (simp_all add: mx_floor_ok_def)
  have "0 < pev (mx_floor pA pB C) b"
  proof (cases "b < l")
    case True then show ?thesis using ray_pos_sound[OF ck(1), of "l - b"] by simp
  next
    case False note l = False
    show ?thesis
    proof (cases "u < b")
      case True then show ?thesis using ray_pos_sound[OF ck(3), of "b - u"] by simp
    next
      case False with l show ?thesis by (intro pos_on_sound[OF ck(2)]) simp_all
    qed
  qed
  then show ?thesis by (intro loss_bound_from_backbone[OF A]) simp
qed

lemma mx_capture_wall_sound:
  assumes ck: "mx_capture_walls pA pB C level (al,ah,bl,bh)"
    and wall: "box_margin al ah bl bh x y = 0" and A: "0 < pev pA y"
  shows "level \<le> L x y"
proof -
  have inside: "box_margin al ah bl bh x y \<le> 0" using wall by simp
  have bounds: "bl \<le> y" "y \<le> bh" using inside by (simp_all add: box_margin_nonpos)
  have edge: "x = al \<or> x = ah \<or> y = bl \<or> y = bh"
    using wall unfolding box_margin_def by (auto simp: max_def split: if_splits; linarith)
  from ck have sign:
    "0 < (C - level) * pev pA bl - (pev pB bl)^2" "0 < (C - level) * pev pA bh - (pev pB bh)^2"
    "pos_on 12 (psub (lev_p C pA pB [al] [0,1]) [level]) bl bh"
    "pos_on 12 (psub (lev_p C pA pB [ah] [0,1]) [level]) bl bh"
    by (simp_all add: mx_capture_walls_def)
  have yedge: "level < L x y" if "y = bl \<or> y = bh"
  proof -
    have "0 < (C - level) * pev pA y - (pev pB y)^2" using that sign(1,2) by blast
    then have low: "level < C - (pev pB y)^2 / pev pA y"
      using A by (simp add: field_simps algebra_simps)
    have "0 \<le> pev pA y * (x - a_star y)^2" using A by simp
    then show ?thesis using backbone_loss[OF less_imp_neq[OF A, symmetric], of x] low by linarith
  qed
  have "level < L al y" "level < L ah y"
    using pos_on_sound[OF sign(3) bounds] pos_on_sound[OF sign(4) bounds] by (simp_all add: L_def)
  with edge yedge show ?thesis by (blast intro: less_imp_le)
qed

lemma mx_capture_rung_sound:
  assumes ck: "mx_capture_rung pA pB C level (al,ah,bl,bh) R" and z: "mx_on_rung R z"
  shows "box_margin al ah bl bh (fst z) (snd z) < 0" "L (fst z) (snd z) < level"
proof -
  from z obtain r where r: "0 \<le> r" "r \<le> 1" "z = edge_point (fst R) (snd R) r"
    by (auto simp: mx_on_rung_def)
  from ck have sign: "pos01 12 (psub [level]
      (lev_p C pA pB [fst (fst R),fst (snd R) - fst (fst R)] [snd (fst R),snd (snd R) - snd (fst R)]))"
    by (simp add: mx_capture_rung_def Let_def)
  have between: "l < (1 - r) * x + r * y \<and> (1 - r) * x + r * y < u"
    if "l < x" "x < u" "l < y" "y < u" for l x y u :: real
  proof -
    have "min x y \<le> (1 - r) * x + r * y" "(1 - r) * x + r * y \<le> max x y"
      by (rule mx_lerp_bounds[OF r(1,2), of "min x y" x y "max x y"]; simp)+
    with that show ?thesis by linarith
  qed
  have xy: "fst z = (1 - r) * fst (fst R) + r * fst (snd R)"
    "snd z = (1 - r) * snd (fst R) + r * snd (snd R)"
    unfolding r(3) by (simp_all add: edge_point_def algebra_simps)
  from ck have left: "al < fst (fst R)" "fst (fst R) < ah" "bl < snd (fst R)" "snd (fst R) < bh"
    and right: "al < fst (snd R)" "fst (snd R) < ah" "bl < snd (snd R)" "snd (snd R) < bh"
    by (simp_all add: mx_capture_rung_def Let_def)
  show "box_margin al ah bl bh (fst z) (snd z) < 0"
    using between[OF left(1,2) right(1,2)] between[OF left(3,4) right(3,4)]
    by (simp add: xy box_margin_neg)
  show "L (fst z) (snd z) < level"
    using pos01_sound[OF sign r(1,2)] by (simp add: r(3) edge_point_def algebra_simps)
qed

abbreviation "mx_critical sl sh z \<equiv>
  sl < snd z \<and> snd z < sh \<and> Fa (fst z) (snd z) = 0 \<and> Fb (fst z) (snd z) = 0"

lemma mx_capture_unique:
  assumes inv: "inventory_ok 12 pA pB start cells"
    and only: "mx_only_root (root_intervals start cells) (sl,sh,is_minimum) l u"
    and uq: "\<exists>!z. mx_critical sl sh z" and q: "mx_critical sl sh q"
    and point: "l \<le> y" "y \<le> u" "Fa x y = 0" "Fb x y = 0"
  shows "(x,y) = q"
proof -
  from critical_inventory(2)[OF inv, of x y] point obtain a b m where
    s: "(a,b,m) \<in> set (root_intervals start cells)" "a < y" "y < b" by blast
  from mx_only_root_sound[OF only s point(1,2)] s point
  have "mx_critical sl sh (x,y)" by auto
  with uq q show ?thesis by (metis ex1E)
qed

lemma mx_capture_orbit:
  assumes inv: "inventory_ok 12 pA pB start cells"
    and member: "(ml,mh,True) \<in> set (root_intervals start cells)"
    and only: "mx_only_root (root_intervals start cells) (ml,mh,True) bl bh"
    and walls: "mx_capture_walls pA pB C level (al,ah,bl,bh)"
    and check: "mx_capture_rung pA pB C level (al,ah,bl,bh) (mx_chain_out R Fs)"
    and chain: "mx_chain_ok pA pB R Fs"
    and orb: "orbit_on {t0..} a b" and entry: "mx_on_rung R (a t0,b t0)"
  defines "q \<equiv> (THE z. mx_critical ml mh z)"
  shows "\<exists>T\<ge>t0. mx_on_rung (mx_chain_out R Fs) (a T,b T) \<and>
       ((\<lambda>t. (a t,b t)) \<longlongrightarrow> q) at_top"
proof -
  note uniq = inventory_unique_critical[OF inv member]
  have crit: "mx_critical ml mh q" unfolding q_def by (rule theI'[OF uniq])
  from mx_chain_reaches[OF chain orb entry] obtain T where T: "t0 \<le> T"
    "mx_on_rung (mx_chain_out R Fs) (a T,b T)" by blast
  have run: "orbit_on {T..} a b"
    by (rule orbit_on_subset[OF orb]) (use T in auto)
  have unique: "(x,y) = q" if "box_margin al ah bl bh x y \<le> 0" "Fa x y = 0" "Fb x y = 0" for x y
    using mx_capture_unique[OF inv only uniq crit, of y x] that by (auto simp: box_margin_nonpos)
  have limit: "((\<lambda>t. (a t,b t)) \<longlongrightarrow> q) at_top"
  proof (rule sublevel_box_capture[OF run, where al=al and ah=ah and bl=bl and bh=bh and c=level])
    show "box_margin al ah bl bh (a T) (b T) < 0" "L (a T) (b T) < level"
      using mx_capture_rung_sound[OF check T(2)] by simp_all
    show "level \<le> L x y" if "box_margin al ah bl bh x y = 0" for x y
      by (rule mx_capture_wall_sound[OF walls that critical_inventory(1)[OF inv]])
    show "(x,y) = q" if "box_margin al ah bl bh x y \<le> 0" "Fa x y = 0" "Fb x y = 0" for x y
      by (rule unique[OF that])
  qed
  with T show ?thesis by (intro exI[of _ T]) simp
qed

theorem mx_capture_connection_forward:
  assumes inv: "inventory_ok 12 pA pB start cells"
    and member: "(ml,mh,True) \<in> set (root_intervals start cells)"
    and only: "mx_only_root (root_intervals start cells) (ml,mh,True) bl bh"
    and walls: "mx_capture_walls pA pB C level (al,ah,bl,bh)"
    and check: "mx_capture_rung pA pB C level (al,ah,bl,bh) (mx_chain_out R Fs)"
    and chain: "mx_chain_ok pA pB R Fs"
    and p: "mx_on_rung R p" "{0..} \<subseteq> gradient.existence_ivl 0 p"
  defines "q \<equiv> (THE z. mx_critical ml mh z)"
  shows "mx_critical ml mh q"
    and "v \<noteq> 0 \<or> w \<noteq> 0 \<Longrightarrow> 0 < hessian_form (fst q) (snd q) v w"
    and "\<exists>T\<ge>0. mx_on_rung (mx_chain_out R Fs) (gradient.flow 0 p T) \<and>
       (gradient.flow 0 p \<longlongrightarrow> q) at_top"
proof -
  note uniq = inventory_unique_critical[OF inv member]
  show crit: "mx_critical ml mh q" unfolding q_def by (rule theI'[OF uniq])
  show "v \<noteq> 0 \<or> w \<noteq> 0 \<Longrightarrow> 0 < hessian_form (fst q) (snd q) v w"
    using crit inventory_hessian_type[OF inv member, of "snd q" "fst q"] by auto
  let ?f = "gradient.flow 0 p"
  have orb: "orbit_on {0..} (\<lambda>t. fst (?f t)) (\<lambda>t. snd (?f t))"
    by (rule gradient_flow_orbit[OF p(2)])
  have entry: "mx_on_rung R (fst (?f 0),snd (?f 0))" using p(1) by simp
  show "\<exists>T\<ge>0. mx_on_rung (mx_chain_out R Fs) (?f T) \<and>
      (?f \<longlongrightarrow> q) at_top"
    using mx_capture_orbit[OF inv member only walls check chain orb entry]
    by (simp add: q_def)
qed

theorem mx_capture_connection:
  assumes inv: "inventory_ok 12 pA pB start cells"
    and member: "(ml,mh,True) \<in> set (root_intervals start cells)"
    and only: "mx_only_root (root_intervals start cells) (ml,mh,True) bl bh"
    and walls: "mx_capture_walls pA pB C level (al,ah,bl,bh)"
    and check: "mx_capture_rung pA pB C level (al,ah,bl,bh) (mx_chain_out R Fs)"
    and chain: "mx_chain_ok pA pB R Fs"
    and p: "mx_on_rung R p" "gradient.existence_ivl 0 p = UNIV"
  defines "q \<equiv> (THE z. mx_critical ml mh z)"
  shows "mx_critical ml mh q"
    and "v \<noteq> 0 \<or> w \<noteq> 0 \<Longrightarrow> 0 < hessian_form (fst q) (snd q) v w"
    and "\<exists>T\<ge>0. mx_on_rung (mx_chain_out R Fs) (gradient.flow 0 p T) \<and>
       (gradient.flow 0 p \<longlongrightarrow> q) at_top"
  using mx_capture_connection_forward[OF inv member only walls check chain p(1)] p(2)
  unfolding q_def by simp_all

theorem mx_partition_connection_forward:
  assumes inv: "inventory_ok 12 pA pB start cells"
    and member: "(ml,mh,True) \<in> set (root_intervals start cells)"
    and only: "mx_only_root (root_intervals start cells) (ml,mh,True) bl bh"
    and walls: "mx_capture_walls pA pB C level (al,ah,bl,bh)"
    and check: "mx_split_ok pA pB C level (al,ah,bl,bh) depth (mx_chain_out R Fs) tails"
    and chain: "mx_chain_ok pA pB R Fs"
    and p: "mx_on_rung R p" "{0..} \<subseteq> gradient.existence_ivl 0 p"
  defines "q \<equiv> (THE z. mx_critical ml mh z)"
  shows "\<exists>T\<ge>0. (\<exists>(S,Gs)\<in>set (zip (mx_partition depth (mx_chain_out R Fs)) tails).
       mx_on_rung (mx_chain_out S Gs) (gradient.flow 0 p T)) \<and>
       (gradient.flow 0 p \<longlongrightarrow> q) at_top"
proof -
  let ?f = "gradient.flow 0 p"
  let ?a = "\<lambda>t. fst (?f t)" let ?b = "\<lambda>t. snd (?f t)"
  let ?parts = "mx_partition depth (mx_chain_out R Fs)"
  have orb: "orbit_on {0..} ?a ?b" by (rule gradient_flow_orbit[OF p(2)])
  have entry: "mx_on_rung R (?a 0,?b 0)" using p(1) by simp
  from mx_chain_reaches[OF chain orb entry] obtain t where t: "0 \<le> t"
    "mx_on_rung (mx_chain_out R Fs) (?a t,?b t)" by blast
  from mx_partition_covers[OF t(2), of depth] obtain i where i:
    "i < length ?parts" "mx_on_rung (?parts ! i) (?a t,?b t)"
    by (auto simp: in_set_conv_nth)
  let ?S = "?parts ! i" let ?G = "tails ! i"
  from check have all: "list_all2 (\<lambda>S G. mx_chain_ok pA pB S G \<and>
      mx_capture_rung pA pB C level (al,ah,bl,bh) (mx_chain_out S G)) ?parts tails"
    by (simp add: mx_split_ok_def)
  from list_all2_nthD[OF all i(1)] have cap: "mx_chain_ok pA pB ?S ?G"
    "mx_capture_rung pA pB C level (al,ah,bl,bh) (mx_chain_out ?S ?G)" by simp_all
  have "i < length tails" using list_all2_lengthD[OF all] i(1) by simp
  with i(1) have pair: "(?S,?G) \<in> set (zip ?parts tails)" by (auto simp: in_set_zip)
  have run: "orbit_on {t..} ?a ?b" by (rule orbit_on_subset[OF orb]) (use t in auto)
  from mx_capture_orbit[OF inv member only walls cap(2,1) run i(2)] obtain T where T:
    "t \<le> T" "mx_on_rung (mx_chain_out ?S ?G) (?f T)" "(?f \<longlongrightarrow> q) at_top"
    unfolding q_def by (simp only: prod.collapse) blast
  have "\<exists>(S,Gs)\<in>set (zip ?parts tails). mx_on_rung (mx_chain_out S Gs) (?f T)"
    by (intro bexI[of _ "(?S,?G)"]) (use T(2) pair in simp_all)
  with T(3) order_trans[OF t(1) T(1)] show ?thesis by (intro exI[of _ T]) simp
qed

theorem mx_partition_connection:
  assumes inv: "inventory_ok 12 pA pB start cells"
    and member: "(ml,mh,True) \<in> set (root_intervals start cells)"
    and only: "mx_only_root (root_intervals start cells) (ml,mh,True) bl bh"
    and walls: "mx_capture_walls pA pB C level (al,ah,bl,bh)"
    and check: "mx_split_ok pA pB C level (al,ah,bl,bh) depth (mx_chain_out R Fs) tails"
    and chain: "mx_chain_ok pA pB R Fs"
    and p: "mx_on_rung R p" "gradient.existence_ivl 0 p = UNIV"
  defines "q \<equiv> (THE z. mx_critical ml mh z)"
  shows "\<exists>T\<ge>0. (\<exists>(S,Gs)\<in>set (zip (mx_partition depth (mx_chain_out R Fs)) tails).
       mx_on_rung (mx_chain_out S Gs) (gradient.flow 0 p T)) \<and>
       (gradient.flow 0 p \<longlongrightarrow> q) at_top"
  using mx_partition_connection_forward[OF inv member only walls check chain p(1)] p(2)
  unfolding q_def by simp_all

end

end
