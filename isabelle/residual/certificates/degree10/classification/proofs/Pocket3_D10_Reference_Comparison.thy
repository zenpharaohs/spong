theory Pocket3_D10_Reference_Comparison
  imports "Spong_Residual_Replay.Wall_Parameter"
begin

text \<open>Only the field on the reference connection must turn monotonically
  with the parameter. The proposed competing path can turn inside the
  reference b interval, since this comparison splits no trajectories into
  charts.\<close>

lemma rotated_reference_graph_barrier:
  fixes x b U :: "real \<Rightarrow> real" and F G :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes neq: "p \<noteq> q" and times: "s \<le> T"
    and inside: "\<And>t. t \<in> {s..T} \<Longrightarrow> b t \<in> {l<..<r}"
    and orbit: "\<And>t. t \<in> {s..T} \<Longrightarrow> (x has_real_derivative p * F (x t) (b t)) (at t)"
      "\<And>t. t \<in> {s..T} \<Longrightarrow> (b has_real_derivative G (x t) (b t)) (at t)"
    and reference: "\<And>y. y \<in> {l<..<r} \<Longrightarrow>
      (U has_real_derivative q * F (U y) y / G (U y) y) (at y)"
    and transverse: "\<And>y. y \<in> {l<..<r} \<Longrightarrow> 0 < F (U y) y"
      "\<And>y. y \<in> {l<..<r} \<Longrightarrow> G (U y) y \<noteq> 0"
    and start: "(q-p) * (x s - U (b s)) \<le> 0"
  shows "(q-p) * (x T - U (b T)) \<le> 0"
proof -
  let ?V = "\<lambda>t. (q-p) * (x t - U (b t))"
  let ?D = "\<lambda>t. (q-p) * (p * F (x t) (b t) - (q * F (U (b t)) (b t) / G (U (b t)) (b t)) * G (x t) (b t))"
  have d: "(?V has_real_derivative ?D t) (at t)" if t: "t \<in> {s..T}" for t
    by (rule DERIV_cmult[OF DERIV_diff[OF orbit(1)[OF t] DERIV_chain2[OF reference[OF inside[OF t]] orbit(2)[OF t]]]])
  have inward: "?D t < 0" if t: "t \<in> {s..T}" and V: "?V t = 0" for t
  proof -
    from V neq have x: "x t = U (b t)" by simp
    from transverse(2)[OF inside[OF t]] have eq:
      "?D t = - ((q-p)^2) * F (U (b t)) (b t)"
      by (simp add: x field_simps power2_eq_square algebra_simps)
    have "0 < (q-p)^2" using neq by simp
    then show ?thesis unfolding eq using transverse(1)[OF inside[OF t]] by simp
  qed
  let ?f = "\<lambda>j::unit. ?V"
  let ?f' = "\<lambda>j::unit. ?D"
  have fin: "finite ({()}::unit set)" and mem: "() \<in> {()}" by simp_all
  have der: "(?f j has_real_derivative ?f' j u) (at u)"
    if "j \<in> {()}" "s \<le> u" "u \<le> T" for j u
    using d[of u] that by simp
  have init: "?f j s \<le> 0" if "j \<in> {()}" for j using start by simp
  have inward': "?f' j u < 0"
    if "j \<in> {()}" "s \<le> u" "u < T" "?f j u = 0"
      "\<And>k. k \<in> {()} \<Longrightarrow> ?f k u \<le> 0" for j u
    using that inward[of u] by simp
  from Fence.barriers[OF fin der init inward' mem times order_refl]
  show ?thesis by simp
qed

theorem rotated_reference_graph_exclusion:
  fixes x b U :: "real \<Rightarrow> real" and F G :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes neq: "p \<noteq> q"
    and inside: "\<And>t. b t \<in> {l<..<r}"
    and orbit: "\<And>t. (x has_real_derivative p * F (x t) (b t)) (at t)"
      "\<And>t. (b has_real_derivative G (x t) (b t)) (at t)"
    and reference: "\<And>y. y \<in> {l<..<r} \<Longrightarrow>
      (U has_real_derivative q * F (U y) y / G (U y) y) (at y)"
    and transverse: "\<And>y. y \<in> {l<..<r} \<Longrightarrow> 0 < F (U y) y"
      "\<And>y. y \<in> {l<..<r} \<Longrightarrow> G (U y) y \<noteq> 0"
    and tails: "eventually (\<lambda>t. (q-p) * (x t - U (b t)) \<le> 0) at_bot"
      "eventually (\<lambda>t. 0 < (q-p) * (x t - U (b t))) at_top"
  shows False
proof -
  let ?H = "\<lambda>t. (q-p) * (x t - U (b t))"
  from tails(1) obtain S where S: "\<And>t. t \<le> S \<Longrightarrow> ?H t \<le> 0"
    unfolding eventually_at_bot_linorder by blast
  from tails(2) obtain T where T: "\<And>t. T \<le> t \<Longrightarrow> 0 < ?H t"
    unfolding eventually_at_top_linorder by blast
  let ?s = "min S T"
  have times: "?s \<le> T" and start: "?H ?s \<le> 0" by (simp_all add: S)
  have stop: "?H T \<le> 0"
    by (rule rotated_reference_graph_barrier[where F=F and G=G and U=U and x=x and b=b, OF neq times _ _ _ reference transverse start])
      (use inside orbit in blast)+
  from T[OF order_refl] stop show False by simp
qed

end
