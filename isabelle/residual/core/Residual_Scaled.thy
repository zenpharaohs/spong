theory Residual_Scaled
  imports Residual_Energy
begin

section \<open>Scale witnesses for the residual patch\<close>

text \<open>
  The proposer supplies common denominators for the exact coefficient lists
  and the slice fields. The checker reconstructs the field polynomials and
  checks each conversion, so an insufficient denominator rejects the packet.
  The subsequent interval sign computations use integer arithmetic.
\<close>

definition res_integer where
  "res_integer d x = \<lfloor>of_int d*x\<rfloor>"

definition res_scalar_exact where
  "res_scalar_exact d x \<longleftrightarrow> of_int (res_integer d x) = of_int d*x"

definition res_integers where
  "res_integers d p = map (res_integer d) p"

definition res_poly_exact where
  "res_poly_exact d p \<longleftrightarrow> 0 < d \<and> list_all (res_scalar_exact d) p"

lemma res_poly_exact_map:
  "res_poly_exact d p \<Longrightarrow> res_of_ints (res_integers d p) = smul (of_int d) p"
  by (induction p) (simp_all add: res_poly_exact_def res_integers_def res_scalar_exact_def)

lemma res_pcomp_scale:
  "pcomp (smul k p) q = smul k (pcomp p q)"
  by (induction p) (simp_all add: res_smul_padd res_pmul_scale)

lemma res_pos_on_scale:
  "0 < k \<Longrightarrow> pos_on 0 (smul k p) a b = pos_on 0 p a b"
  by (simp add: pos_on_def res_pcomp_scale res_pos1_scale)

definition res_iupper where
  "res_iupper b n k p l u d =
    res_ipos_on (res_iadd [n*k] (map ((*) (-b)) p)) l u d"

definition res_ilower where
  "res_ilower b n k p l u d =
    res_ipos_on (res_iadd (map ((*) b) p) [-(n*k)]) l u d"

lemma res_iupper_eq:
  assumes b: "0 < b" and k: "0 < k" and d: "0 < d"
    and pn: "res_of_ints ns = smul (of_int k) p"
    and bn: "(of_int n::real) = of_int b * c"
  shows "res_iupper b n k ns l u d =
    pos_on 0 (psub [c] p) (of_int l/of_int d) (of_int u/of_int d)"
proof -
  have "(of_int b::real)*of_int k > 0" using b k by simp
  moreover have "res_of_ints (res_iadd [n*k] (map ((*) (-b)) ns)) =
    smul (of_int b*of_int k) (psub [c] p)"
    by (simp add: pn bn psub_def res_smul_smul res_smul_padd mult_ac)
  ultimately show ?thesis unfolding res_iupper_def res_ipos_on_eq[OF d]
    by (simp add: res_pos_on_scale)
qed

lemma res_ilower_eq:
  assumes b: "0 < b" and k: "0 < k" and d: "0 < d"
    and pn: "res_of_ints ns = smul (of_int k) p"
    and bn: "(of_int n::real) = of_int b * c"
  shows "res_ilower b n k ns l u d =
    pos_on 0 (psub p [c]) (of_int l/of_int d) (of_int u/of_int d)"
proof -
  have "(of_int b::real)*of_int k > 0" using b k by simp
  moreover have "res_of_ints (res_iadd (map ((*) b) ns) [-(n*k)]) =
    smul (of_int b*of_int k) (psub p [c])"
    by (simp add: pn bn psub_def res_smul_smul res_smul_padd mult_ac)
  ultimately show ?thesis unfolding res_ilower_def res_ipos_on_eq[OF d]
    by (simp add: res_pos_on_scale)
qed

definition res_scaled_bounds where
  "res_scaled_bounds b lo hi k ns l u d =
    (res_ilower b (res_integer b lo) k ns l u d \<and>
     res_iupper b (res_integer b hi) k ns l u d)"

lemma res_scaled_bounds_eq:
  assumes "0 < b" "0 < k" "0 < d" "res_of_ints ns = smul (of_int k) p"
    "res_scalar_exact b lo" "res_scalar_exact b hi"
  shows "res_scaled_bounds b lo hi k ns l u d =
    residual_bounds p (of_int l/of_int d) (of_int u/of_int d) lo hi"
  using assms
  unfolding res_scaled_bounds_def residual_bounds_def res_scalar_exact_def
  by (simp add: res_ilower_eq res_iupper_eq)

datatype residual_scales = RScales
  (rs_coord: int) (rs_bound: int) (rs_t0: int) (rs_t1: int) (rs_t2: int) (rs_h0: int) (rs_h1: int)
  (rs_defect: int) (rs_primitive: int)

definition res_frame_exact where
  "res_frame_exact ds bs S =
    (res_scalar_exact ds (rleft S) \<and> res_scalar_exact ds (rright S) \<and>
     list_all (res_scalar_exact bs)
       [rtlo S,rthi S,-rtlin S,rtlin S,rqlo S,rqhi S,rhhi S,-rhlin S,rhlin S])"

definition res_scaled_slice where
  "res_scaled_slice sc t0 t1 t2 h0 h1 energy e0 S =
    (let ds=rs_coord sc; bs=rs_bound sc; il=res_integer ds (rleft S); iu=res_integer ds (rright S);
         l=rleft S; u=rright S; r=rradius S; L=residual_lower S; U=residual_upper S;
         k=residual_lambda S; K=residual_weight S; E=energy iu-energy il
     in res_frame_exact ds bs S \<and>
        l < u \<and> 0 < e0 \<and> 0 < r \<and> 0 < rerror S \<and> 0 < L \<and> 0 < U \<and> 0 < k \<and>
        res_scaled_bounds bs (rtlo S) (rthi S) (rs_t0 sc) t0 il iu ds \<and>
        res_scaled_bounds bs (-rtlin S) (rtlin S) (rs_t1 sc) t1 il iu ds \<and>
        res_scaled_bounds bs (rqlo S) (rqhi S) (rs_t2 sc) t2 il iu ds \<and>
        res_iupper bs (res_integer bs (rhhi S)) (rs_h0 sc) h0 il iu ds \<and>
        res_scaled_bounds bs (-rhlin S) (rhlin S) (rs_h1 sc) h1 il iu ds \<and>
        e0^2 + K*E < r^2 \<and>
        e0^2 * inverse ((1+k*(u-l)/8)^8) + K*E \<le> rerror S ^ 2)"

lemma res_scaled_slice_eq:
  assumes exact: "res_frame_exact (rs_coord sc) (rs_bound sc) S"
    and scales: "0 < rs_coord sc" "0 < rs_bound sc"
      "res_poly_exact (rs_t0 sc) T0" "res_poly_exact (rs_t1 sc) T1"
      "res_poly_exact (rs_t2 sc) T2" "res_poly_exact (rs_h0 sc) H0"
      "res_poly_exact (rs_h1 sc) H1"
    and energy_at: "\<And>x. energy_at x = pev energy (of_int x/of_int (rs_coord sc))"
  shows "res_scaled_slice sc (res_integers (rs_t0 sc) T0) (res_integers (rs_t1 sc) T1)
       (res_integers (rs_t2 sc) T2) (res_integers (rs_h0 sc) H0)
       (res_integers (rs_h1 sc) H1) energy_at e0 S =
     check_residual_slice_with T0 T1 T2 H0 H1 energy e0 S"
proof -
  let ?d = "rs_coord sc"
  let ?b = "rs_bound sc"
  from exact scales(1) have coord:
    "of_int (res_integer ?d (rleft S))/of_int ?d = rleft S"
    "of_int (res_integer ?d (rright S))/of_int ?d = rright S"
    by (simp_all add: res_frame_exact_def res_scalar_exact_def)
  from exact have bounds:
    "res_scalar_exact ?b (rtlo S)" "res_scalar_exact ?b (rthi S)"
    "res_scalar_exact ?b (-rtlin S)" "res_scalar_exact ?b (rtlin S)"
    "res_scalar_exact ?b (rqlo S)" "res_scalar_exact ?b (rqhi S)"
    "res_scalar_exact ?b (rhhi S)" "res_scalar_exact ?b (-rhlin S)" "res_scalar_exact ?b (rhlin S)"
    by (simp_all add: res_frame_exact_def)
  from scales(3-7) have pos:
    "0 < rs_t0 sc" "0 < rs_t1 sc" "0 < rs_t2 sc" "0 < rs_h0 sc" "0 < rs_h1 sc"
    by (simp_all add: res_poly_exact_def)
  note repr = res_poly_exact_map[OF scales(3)] res_poly_exact_map[OF scales(4)]
    res_poly_exact_map[OF scales(5)] res_poly_exact_map[OF scales(6)] res_poly_exact_map[OF scales(7)]
  note signs =
    res_scaled_bounds_eq[OF scales(2) pos(1) scales(1) repr(1) bounds(1,2)]
    res_scaled_bounds_eq[OF scales(2) pos(2) scales(1) repr(2) bounds(3,4)]
    res_scaled_bounds_eq[OF scales(2) pos(3) scales(1) repr(3) bounds(5,6)]
    res_iupper_eq[OF scales(2) pos(4) scales(1) repr(4), OF bounds(7)[unfolded res_scalar_exact_def]]
    res_scaled_bounds_eq[OF scales(2) pos(5) scales(1) repr(5) bounds(8,9)]
  show ?thesis by (simp add: res_scaled_slice_def check_residual_slice_with_def Let_def signs energy_at coord exact)
qed

lemma res_chain_check_mono:
  assumes "\<And>e S. f e S \<Longrightarrow> g e S" "residual_chain_check f l e0 e1 Ss"
  shows "residual_chain_check g l e0 e1 Ss"
  using assms by (induction Ss arbitrary: l e0) auto

definition res_scaled_patch_polys where
  "res_scaled_patch_polys pA pB b0 w p =
    (let a=chart_A_poly pA b0 w; b=chart_B_poly pB b0 w;
         da=chart_dA_poly pA b0 w; db=chart_dB_poly pB b0 w;
         pda=pmul p da;
         T0=pmul p (psub (smul 2 db) pda); T1=smul 2 (psub db pda); T2=smul (-1) da;
         V0=smul (2*abs w) (psub b (pmul p a)); V1=smul (-2*abs w) a;
         H0=psub (pmul V1 T0) (pmul V0 T1); H1=smul (-1) (pmul V0 T2);
         D=psub (pmul (pder p) T0) V0
     in (T0,T1,T2,H0,H1,D))"

lemma res_scaled_patch_polys_eq:
  "res_scaled_patch_polys pA pB b0 w p =
    (res_T0_poly pA pB b0 w p, res_T1_poly pA pB b0 w p, res_T2_poly pA b0 w,
     res_H0_poly pA pB b0 w p, res_H1_poly pA pB b0 w p, res_defect_poly pA pB b0 w p)"
  by (simp only: res_scaled_patch_polys_def Let_def res_T0_poly_def res_T1_poly_def res_T2_poly_def
      res_H0_poly_def res_H1_poly_def res_V0_poly_def res_V1_poly_def res_defect_poly_def)

definition check_scaled_residual_patch where
  "check_scaled_residual_patch pA pB b0 w p sc l e0 e1 Ss =
    (let (T0,T1,T2,H0,H1,D)=res_scaled_patch_polys pA pB b0 w p;
         d=rs_defect sc; m=rs_primitive sc;
         Q=res_integers d D; squared=res_imul Q Q
     in 0 < rs_coord sc \<and> 0 < rs_bound sc \<and>
       res_poly_exact (rs_t0 sc) T0 \<and> res_poly_exact (rs_t1 sc) T1 \<and>
       res_poly_exact (rs_t2 sc) T2 \<and> res_poly_exact (rs_h0 sc) H0 \<and>
       res_poly_exact (rs_h1 sc) H1 \<and> res_poly_exact d D \<and>
       res_primitive_scale_ok m (length squared) \<and>
       residual_chain_check
        (res_scaled_slice sc (res_integers (rs_t0 sc) T0)
          (res_integers (rs_t1 sc) T1) (res_integers (rs_t2 sc) T2)
          (res_integers (rs_h0 sc) H0) (res_integers (rs_h1 sc) H1)
          (res_integer_energy_at (0 # res_integer_primitive m 1 squared) m d (rs_coord sc))) l e0 e1 Ss)"

theorem check_scaled_residual_patch_sound:
  assumes "check_scaled_residual_patch pA pB b0 w p sc l e0 e1 Ss"
  shows "check_residual_patch pA pB b0 w p l e0 e1 Ss"
proof -
  let ?T0 = "res_T0_poly pA pB b0 w p"
  let ?T1 = "res_T1_poly pA pB b0 w p"
  let ?T2 = "res_T2_poly pA b0 w"
  let ?H0 = "res_H0_poly pA pB b0 w p"
  let ?H1 = "res_H1_poly pA pB b0 w p"
  let ?D = "res_defect_poly pA pB b0 w p"
  let ?E = "res_energy_poly pA pB b0 w p"
  let ?d = "rs_defect sc"
  let ?m = "rs_primitive sc"
  let ?Q = "res_integers ?d ?D"
  let ?squared = "res_imul ?Q ?Q"
  let ?Eint = "0 # res_integer_primitive ?m 1 ?squared"
  let ?at = "res_integer_energy_at ?Eint ?m ?d (rs_coord sc)"
  let ?f = "res_scaled_slice sc (res_integers (rs_t0 sc) ?T0) (res_integers (rs_t1 sc) ?T1)
    (res_integers (rs_t2 sc) ?T2) (res_integers (rs_h0 sc) ?H0) (res_integers (rs_h1 sc) ?H1) ?at"
  from assms have sc:
    "0 < rs_coord sc" "0 < rs_bound sc" "res_poly_exact (rs_t0 sc) ?T0"
    "res_poly_exact (rs_t1 sc) ?T1" "res_poly_exact (rs_t2 sc) ?T2"
    "res_poly_exact (rs_h0 sc) ?H0" "res_poly_exact (rs_h1 sc) ?H1"
    and d: "res_poly_exact ?d ?D" and m: "res_primitive_scale_ok ?m (length ?squared)"
    and chain: "residual_chain_check ?f l e0 e1 Ss"
    by (simp_all add: check_scaled_residual_patch_def res_scaled_patch_polys_eq Let_def)
  have exact: "res_of_ints ?Eint = smul (of_int ?m * (of_int ?d)^2) ?E"
    using res_integer_energy_real[OF res_poly_exact_map[OF d] m]
    by (simp only: res_energy_poly_def)
  have pos: "0 < ?m" "0 < ?d" using m d
    by (simp_all add: res_primitive_scale_ok_def res_poly_exact_def)
  have at: "\<And>x. ?at x = pev ?E (of_int x/of_int (rs_coord sc))"
    by (rule res_integer_energy_at_eq[OF exact pos sc(1)])
  show ?thesis unfolding check_residual_patch_def
  proof (rule res_chain_check_mono[OF _ chain])
    fix e S assume ok: "?f e S"
    then have "res_frame_exact (rs_coord sc) (rs_bound sc) S"
      by (simp add: res_scaled_slice_def Let_def)
    with ok show "check_residual_slice_with ?T0 ?T1 ?T2 ?H0 ?H1 ?E e S"
      using res_scaled_slice_eq[OF _ sc at] by blast
  qed
qed

end
