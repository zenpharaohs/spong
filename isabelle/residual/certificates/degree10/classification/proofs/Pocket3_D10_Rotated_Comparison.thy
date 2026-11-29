theory Pocket3_D10_Rotated_Comparison
  imports "Pocket3_D10_Reference_Comparison"
    "Spong_Residual_Replay.Wall_Parameter"
begin

lemma globally_monotone_reference:
  fixes X Y F G :: "real \<Rightarrow> real"
  assumes dx: "\<And>t. (X has_real_derivative F t) (at t)"
    and dy: "\<And>t. (Y has_real_derivative G t) (at t)"
    and speed: "\<And>t. 0 < G t"
    and Yl: "(Y \<longlongrightarrow> l) at_bot" and Yr: "(Y \<longlongrightarrow> r) at_top"
  obtains J where "strict_mono Y"
    "\<And>t. Y t \<in> {l<..<r}"
    "\<And>b. b \<in> {l<..<r} \<Longrightarrow> Y (J b) = b"
    "\<And>b. b \<in> {l<..<r} \<Longrightarrow> ((X \<circ> J) has_real_derivative F (J b) / G (J b)) (at b)"
proof -
  have mono: "strict_mono Y"
  proof (rule strict_monoI)
    fix t u :: real assume tu: "t < u"
    have M: "strict_mono_on {..u} Y" by (rule wall_increasing_coordinate[OF dy speed])
    have mem: "t \<in> {..u}" "u \<in> {..u}" using tu by simp_all
    show "Y t < Y u" by (rule strict_mono_onD[OF M mem tu])
  qed
  have weak: "l \<le> Y t" "Y t \<le> r" for t
  proof -
    have p: "eventually (\<lambda>u. Y u \<le> Y t) at_bot"
    proof (rule eventually_at_bot_linorderI[of t])
      fix u assume "u \<le> t"
      then show "Y u \<le> Y t" by (rule strict_mono_leD[OF mono])
    qed
    have q: "eventually (\<lambda>u. Y t \<le> Y u) at_top"
    proof (rule eventually_at_top_linorderI[of t])
      fix u assume "t \<le> u"
      then show "Y t \<le> Y u" by (rule strict_mono_leD[OF mono])
    qed
    show "l \<le> Y t" by (rule tendsto_le[OF _ tendsto_const Yl p]) simp
    show "Y t \<le> r" by (rule tendsto_le[OF _ Yr tendsto_const q]) simp
  qed
  have inside: "Y t \<in> {l<..<r}" for t
  proof -
    have "Y (t-1) < Y t" "Y t < Y (t+1)" by (rule strict_monoD[OF mono], simp)+
    from le_less_trans[OF weak(1)[of "t-1"] this(1)]
      less_le_trans[OF this(2) weak(2)[of "t+1"]] show ?thesis by simp
  qed
  have co: "isCont Y t" for t by (rule DERIV_isCont[OF dy])
  have later: "\<exists>t. b < Y t" if "b < r" for b
  proof -
    from order_tendstoD(1)[OF Yr that] obtain T where "\<And>u. T \<le> u \<Longrightarrow> b < Y u"
      unfolding eventually_at_top_linorder by blast
    then have "b < Y T" by simp
    then show ?thesis by blast
  qed
  let ?J = "inv_into UNIV Y"
  have inj: "inj Y" by (rule strict_mono_on_imp_inj_on[OF mono])
  have inverse: "Y (?J b) = b" if b: "b \<in> {l<..<r}" for b
  proof -
    have br: "b < r" using b by simp
    from later[OF br] obtain T where T: "b < Y T" by blast
    have lb: "l < b" using b by simp
    from order_tendstoD(2)[OF Yl lb] eventually_le_at_bot[of T]
    have "eventually (\<lambda>u. Y u < b \<and> u \<le> T) at_bot" by eventually_elim simp
    then obtain U where U: "Y U < b" "U \<le> T" using eventually_happens by fastforce
    have co': "continuous_on {U..T} Y" by (rule continuous_at_imp_continuous_on) (use co in blast)
    from IVT'[OF less_imp_le[OF U(1)] less_imp_le[OF T] U(2) co']
    have "b \<in> range Y" by blast
    then show ?thesis by (rule f_inv_into_f)
  qed
  have dJ: "(?J has_real_derivative inverse (G (?J b))) (at b)" if b: "b \<in> {l<..<r}" for b
  proof -
    have br: "b < r" using b by simp
    from later[OF br] obtain T where T: "b < Y T" by blast
    let ?I = "inv_into {..T} Y"
    have low: "l < Y t" if "t \<le> T" for t using inside[of t] by simp
    note I = wall_projection_inverse[where T=T, OF dy speed low Yl, simplified]
    have agreement: "?I w = ?J w" if w: "w \<in> {l<..<Y T}" for w
    proof -
      have "l < w \<and> w \<le> Y T" "w \<in> {l<..<r}" using w inside[of T] by auto
      from I(1)[OF this(1)] inverse[OF this(2)] have "Y (?I w) = Y (?J w)" by simp
      then show ?thesis by (rule injD[OF inj])
    qed
    have b': "b \<in> {l<..<Y T}" using b T by simp
    have eq: "eventually (\<lambda>w. ?I w = ?J w) (nhds b)"
      by (rule eventually_mono[OF eventually_nhds_in_open[OF open_greaterThanLessThan b'] agreement])
    have deriv: "(?I has_real_derivative inverse (G (?J b))) (at b)"
      proof -
        have "l < b \<and> b < Y T" using b' by simp
        from I(3)[OF this] show ?thesis by (simp only: agreement[OF b'])
      qed
    show ?thesis by (rule DERIV_cong_ev[OF refl eq refl, THEN iffD1, OF deriv])
  qed
  have "(X \<circ> ?J has_real_derivative F (?J b) / G (?J b)) (at b)" if b: "b \<in> {l<..<r}" for b
    using DERIV_chain2[OF dx[of "?J b"] dJ[OF b]] by (simp only: comp_def divide_inverse)
  from that[OF mono inside inverse this] show thesis .
qed

lemma ordered_slopes_at_section:
  fixes k h d x X x0 :: real
  assumes kh: "k < h"
    and a: "\<bar>x-x0-k * d\<bar> < (h-k)/3 * \<bar>d\<bar>"
    and b: "\<bar>X-x0-h * d\<bar> < (h-k)/3 * \<bar>d\<bar>"
  shows "0 < d \<Longrightarrow> x < X" and "d < 0 \<Longrightarrow> X < x"
proof -
  have gap: "0 < (h-k) / 3" using kh by simp
  have left: "x<X" if d: "0<d"
    and a: "\<bar>x-x0-k * d\<bar> < (h-k)/3 * \<bar>d\<bar>"
    and b: "\<bar>X-x0-h * d\<bar> < (h-k)/3 * \<bar>d\<bar>" for x X d
  proof -
    have d': "0 < (h-k)/3 * d" by (rule mult_pos_pos[OF gap d])
    have dist: "(h-k)*d = 3*((h-k)/3 * d)" by (simp add: mult_ac)
    have a': "x-x0-k * d < (h-k)/3 * d" using a
      unfolding abs_of_pos[OF d] abs_less_iff by blast
    have neg: "-(X-x0-h * d) < (h-k)/3 * d" using b
      unfolding abs_of_pos[OF d] abs_less_iff by blast
    have flip: "-v < w \<Longrightarrow> -w < v" for v w :: real by linarith
    have b': "-((h-k)/3 * d) < X-x0-h * d" by (rule flip[OF neg])
    have bridge: "x < X" if "x-x0-u < v" "-v < X-x0-w" "w-u=3 * v" "0<v" for u v w :: real
      using that by linarith
    show ?thesis by (rule bridge[OF a' b' dist[unfolded left_diff_distrib] d'])

  qed
  show "0<d \<Longrightarrow> x<X" by (rule left[OF _ a b])
  assume "d<0"
  then have d: "0 < -d" by simp
  have ar: "\<bar>(2 * x0-x) - x0 - k*(-d)\<bar> < (h-k)/3 * \<bar>-d\<bar>"
  proof -
    have "(2 * x0-x)-x0-k*(-d) = -(x-x0-k * d)" by (simp add: algebra_simps)
    with a show ?thesis by (simp only: abs_minus_cancel)
  qed
  have br: "\<bar>(2 * x0-X) - x0 - h*(-d)\<bar> < (h-k)/3 * \<bar>-d\<bar>"
  proof -
    have "(2 * x0-X)-x0-h*(-d) = -(X-x0-h * d)" by (simp add: algebra_simps)
    with b show ?thesis by (simp only: abs_minus_cancel)
  qed
  from left[OF d ar br] show "X<x" by simp
qed

lemma side_order_from_slopes:
  fixes m n k h d x X x0 :: real
  assumes ord: "m<n \<Longrightarrow> k<h" "n<m \<Longrightarrow> h<k" and neq: "m\<noteq>n"
    and a: "\<bar>x-x0-k * d\<bar> < \<bar>h-k\<bar>/3 * \<bar>d\<bar>"
    and b: "\<bar>X-x0-h * d\<bar> < \<bar>h-k\<bar>/3 * \<bar>d\<bar>"
  shows "0<d \<Longrightarrow> (n-m)*(x-X)<0" and "d<0 \<Longrightarrow> 0<(n-m)*(x-X)"
proof -
  have ordered: "(0<d \<longrightarrow> (n-m)*(x-X)<0) \<and> (d<0 \<longrightarrow> 0<(n-m)*(x-X))"
  proof (cases "m<n")
    case True
    from True have kh: "k<h" by (rule ord(1))
    then have eq: "\<bar>h-k\<bar>=h-k" by simp
    from ordered_slopes_at_section[OF kh a[unfolded eq] b[unfolded eq]] True
    show ?thesis by (auto simp: mult_less_0_iff zero_less_mult_iff)
  next
    case False
    with neq have p: "n<m" by simp
    from p have kh: "h<k" by (rule ord(2))
    then have eq: "\<bar>h-k\<bar>=k-h" by (simp add: abs_if)
    from ordered_slopes_at_section[OF kh b[unfolded eq] a[unfolded eq]] p
    show ?thesis by (auto simp: mult_less_0_iff zero_less_mult_iff)
  qed
  then show "0<d \<Longrightarrow> (n-m)*(x-X)<0" "d<0 \<Longrightarrow> 0<(n-m)*(x-X)" by blast+
qed

theorem comparison_from_saddle_slopes:
  fixes x b X Y :: "real \<Rightarrow> real" and F G :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes ode: "\<And>t. (x has_real_derivative m * F (x t) (b t)) (at t)"
    "\<And>t. (b has_real_derivative G (x t) (b t)) (at t)"
    and ref: "\<And>t. (X has_real_derivative n * F (X t) (Y t)) (at t)"
    "\<And>t. (Y has_real_derivative G (X t) (Y t)) (at t)"
    and speed: "\<And>t. 0 < F (X t) (Y t)" "\<And>t. 0 < G (X t) (Y t)"
    and limits: "(b \<longlongrightarrow> l) at_bot" "(b \<longlongrightarrow> r) at_top"
      "(Y \<longlongrightarrow> l) at_bot" "(Y \<longlongrightarrow> r) at_top"
    and inside: "\<And>t. b t \<in> {l<..<r}"
    and left_order: "m<n \<Longrightarrow> k<h" "n<m \<Longrightarrow> h<k"
    and right_order: "m<n \<Longrightarrow> k'<h'" "n<m \<Longrightarrow> h'<k'"
    and slopes: "\<And>e. 0<e \<Longrightarrow> eventually (\<lambda>t. \<bar>x t-x0-k*(b t-l)\<bar> < e*\<bar>b t-l\<bar>) at_bot"
      "\<And>e. 0<e \<Longrightarrow> eventually (\<lambda>t. \<bar>x t-x1-k'*(b t-r)\<bar> < e*\<bar>b t-r\<bar>) at_top"
      "\<And>e. 0<e \<Longrightarrow> eventually (\<lambda>t. \<bar>X t-x0-h*(Y t-l)\<bar> < e*\<bar>Y t-l\<bar>) at_bot"
      "\<And>e. 0<e \<Longrightarrow> eventually (\<lambda>t. \<bar>X t-x1-h'*(Y t-r)\<bar> < e*\<bar>Y t-r\<bar>) at_top"
  shows "m=n"
proof (rule ccontr)
  assume neq: "m \<noteq> n"
  then have hk: "h \<noteq> k" "h' \<noteq> k'" using left_order right_order by (metis less_irrefl neq_iff)+
  let ?e = "\<bar>h-k\<bar>/3"
  let ?e' = "\<bar>h'-k'\<bar>/3"
  have ee: "0 < ?e" "0 < ?e'" using hk by simp_all
  obtain J where mono: "strict_mono Y" and Y: "\<And>t. Y t \<in> {l<..<r}"
      and inv: "\<And>y. y \<in> {l<..<r} \<Longrightarrow> Y (J y) = y"
      and d: "\<And>y. y \<in> {l<..<r} \<Longrightarrow>
        ((X \<circ> J) has_real_derivative (n * F (X (J y)) (Y (J y))) / G (X (J y)) (Y (J y))) (at y)"
    by (rule globally_monotone_reference[OF ref speed(2) limits(3,4)]) blast
  let ?U = "X \<circ> J"
  have dU: "(?U has_real_derivative n * F (?U y) y / G (?U y) y) (at y)" if "y \<in> {l<..<r}" for y
    using d[OF that] inv[OF that] by (simp add: comp_def)
  have trans: "0 < F (?U y) y" "G (?U y) y \<noteq> 0" if "y \<in> {l<..<r}" for y
    using inv[OF that] speed[of "J y"] by (simp_all add: comp_def)
  let ?D = "\<lambda>t. (n-m)*(x t-?U (b t))"
  have left: "eventually (\<lambda>t. ?D t \<le> 0) at_bot"
  proof -
    from slopes(3)[OF ee(1)] obtain S where
      S: "\<And>t. t \<le> S \<Longrightarrow> \<bar>X t-x0-h*(Y t-l)\<bar> < ?e*\<bar>Y t-l\<bar>"
      unfolding eventually_at_bot_linorder by blast
    have LS: "l < Y S" using Y[of S] by simp
    from slopes(1)[OF ee(1)] order_tendstoD(2)[OF limits(1) LS] show ?thesis
    proof eventually_elim
      fix t assume a: "\<bar>x t-x0-k*(b t-l)\<bar> < ?e*\<bar>b t-l\<bar>" and b: "b t < Y S"
      have eq: "Y (J (b t)) = b t" by (rule inv[OF inside])
      have j: "J (b t) \<le> S" using mono b eq by (metis strict_mono_less less_imp_le)
      from S[OF j] eq have rr: "\<bar>?U (b t)-x0-h*(b t-l)\<bar> < ?e*\<bar>b t-l\<bar>" by (simp add: comp_def)
      have ld: "0 < b t-l" using inside[of t] by simp
      from side_order_from_slopes(1)[OF left_order neq a rr ld] show "?D t \<le> 0" by simp
    qed
  qed
  have right: "eventually (\<lambda>t. 0 < ?D t) at_top"
  proof -
    from slopes(4)[OF ee(2)] obtain S where
      S: "\<And>t. S \<le> t \<Longrightarrow> \<bar>X t-x1-h'*(Y t-r)\<bar> < ?e'*\<bar>Y t-r\<bar>"
      unfolding eventually_at_top_linorder by blast
    have RS: "Y S < r" using Y[of S] by simp
    from slopes(2)[OF ee(2)] order_tendstoD(1)[OF limits(2) RS] show ?thesis
    proof eventually_elim
      fix t assume a: "\<bar>x t-x1-k'*(b t-r)\<bar> < ?e'*\<bar>b t-r\<bar>" and b: "Y S < b t"
      have eq: "Y (J (b t)) = b t" by (rule inv[OF inside])
      have j: "S \<le> J (b t)" using mono b eq by (metis strict_mono_less less_imp_le)
      from S[OF j] eq have rr: "\<bar>?U (b t)-x1-h'*(b t-r)\<bar> < ?e'*\<bar>b t-r\<bar>" by (simp add: comp_def)
      have rd: "b t-r < 0" using inside[of t] by simp
      show "0 < ?D t" by (rule side_order_from_slopes(2)[OF right_order neq a rr rd])
    qed
  qed
  show False
    by (rule rotated_reference_graph_exclusion[where F=F and G=G, OF neq inside ode dU trans left right])
qed

end
