theory Pocket3_D10_Confinement
  imports "Pocket3_D10_Right_Flank"
    "Pocket3_D10_Mixed_Quadrant"
begin

context model
begin

lemma complete_connection_nonstationary:
  assumes all: "gradient.existence_ivl 0 z = UNIV"
    and past: "(gradient.flow 0 z \<longlongrightarrow> s) at_bot"
    and future: "(gradient.flow 0 z \<longlongrightarrow> t) at_top"
    and distinct: "s \<noteq> t"
  shows "gradient_flow_field (gradient.flow 0 z v) \<noteq> 0"
proof
  assume zero: "gradient_flow_field (gradient.flow 0 z v) = 0"
  have mem: "v \<in> gradient.existence_ivl 0 z" "v + (-v) \<in> gradient.existence_ivl 0 z"
    by (simp_all add: all)
  from gradient_flow_rebase[OF mem] gradient_flow_stationary[OF zero, of 0 "-v"]
  have "z = gradient.flow 0 z v" by simp
  with zero have stat: "gradient_flow_field z = 0" by simp
  have "gradient.flow 0 z = (\<lambda>_. z)" by (rule ext) (rule gradient_flow_stationary[OF stat])
  with past future distinct show False by (simp add: tendsto_const_iff)
qed

lemma complete_connection_above_B_root:
  assumes all: "gradient.existence_ivl 0 z = UNIV"
    and past: "(gradient.flow 0 z \<longlongrightarrow> (0,l)) at_bot"
    and future: "(gradient.flow 0 z \<longlongrightarrow> (x,r)) at_top"
    and lr: "l < r" and root: "pev pB l = 0" and A: "0 \<le> pev pA l"
  shows "l < snd (gradient.flow 0 z T)"
proof (rule ccontr)
  let ?q = "gradient.flow 0 z"
  let ?b = "\<lambda>t. snd (?q t)"
  have different: "(0,l) \<noteq> (x,r)" using lr by auto
  have nz: "z \<noteq> (0,l)"
    using complete_connection_nonstationary[OF all past future different, of 0] root
    by (auto simp: gradient_flow_field_def Fa_def Fb_def zero_prod_def)
  have roof: "L (fst (?q t)) (?b t) < C" for t
    by (rule past_roof_strict[OF _ past nz]) (simp_all add: all)
  assume "\<not> l < ?b T"
  then have T: "?b T \<le> l" by simp
  have bl: "(?b \<longlongrightarrow> r) at_top" using tendsto_snd[OF future] by simp
  from order_tendstoD(1)[OF bl lr] eventually_ge_at_top[of T]
  have "eventually (\<lambda>t. l < ?b t \<and> T \<le> t) at_top" by eventually_elim simp
  then obtain S where S: "l < ?b S" "T \<le> S" using eventually_happens by force
  have cont: "continuous_on {T..S} ?b"
    using gradient_flow_orbit[of "{T..S}" 0 z]
    by (auto simp: all orbit_on_def intro!: continuous_at_imp_continuous_on DERIV_isCont)
  from IVT'[OF T less_imp_le[OF S(1)] S(2) cont] obtain v where v: "?b v = l" by blast
  have "0 \<le> (fst (?q v))^2 * pev pA l" using A by simp
  moreover have "(fst (?q v))^2 * pev pA l < 0"
    using roof[of v] v root by (simp add: L_def)
  ultimately show False by simp
qed

lemma complete_connection_below_N_saddle:
  assumes all: "gradient.existence_ivl 0 z = UNIV"
    and past: "(gradient.flow 0 z \<longlongrightarrow> s) at_bot"
    and future: "(gradient.flow 0 z \<longlongrightarrow> (x,r)) at_top"
    and lr: "snd s < r"
    and stat: "gradient_flow_field (x,r) = 0" and saddle: "hessian_det x r < 0"
    and data: "0 < x" "0 < pev pA r" "0 < pev (pder pA) r"
    and no_right: "\<And>t. r \<le> snd (gradient.flow 0 z t) \<Longrightarrow> fst (gradient.flow 0 z t) < x"
    and no_return: "\<And>t u. r \<le> snd (gradient.flow 0 z t) \<Longrightarrow> t \<le> u \<Longrightarrow>
        r \<le> snd (gradient.flow 0 z u)"
  shows "snd (gradient.flow 0 z T) < r"
proof (rule ccontr)
  let ?q = "gradient.flow 0 z"
  let ?a = "\<lambda>t. fst (?q t)"
  let ?b = "\<lambda>t. snd (?q t)"
  have orb: "orbit_on UNIV ?a ?b" by (rule gradient_flow_orbit) (simp add: all)
  have lim: "((\<lambda>t. (?a t,?b t)) \<longlongrightarrow> (x,r)) at_top" using future by simp
  have neq: "s \<noteq> (x,r)" using lr by auto
  have moving: "(?a t,?b t) \<noteq> (x,r)" for t
    using complete_connection_nonstationary[OF all past future neq, of t] stat by auto
  assume "\<not> ?b T < r"
  then have T: "r \<le> ?b T" by simp
  have ev: "eventually (\<lambda>t. ?a t \<le> x \<and> r \<le> ?b t) at_top"
  proof (rule eventually_at_top_linorderI[of T])
    fix t assume "T \<le> t"
    from no_return[OF T this] no_right[of t] show "?a t \<le> x \<and> r \<le> ?b t" by simp
  qed
  show False by (rule saddle_cannot_approach_mixed_quadrant[OF orb lim moving stat saddle data ev])
qed

end

end
