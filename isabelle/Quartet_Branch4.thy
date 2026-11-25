theory Quartet_Branch4
  imports Quartet_Branch4_Data Quartet_Launch
begin

text \<open>
  The first segment is the checked launch edge. By the last fan exit
  the orbit is already in the compact basin witness, at the handoff to
  the thirteen graph cells. The ladder also proves traversal past the
  last graph rung.
\<close>

definition branch4_binding where
  "branch4_binding A B R S G =
    (map rrt A = quartet_A \<and> map rrt B = quartet_B \<and>
     sp0 R = fst c2 \<and> sq0 R = snd c2 \<and>
     sdp R = fst c3 - fst c2 \<and> sdq R = snd c3 - snd c2 \<and>
     pos01 10 (su S) \<and> pos01 10 (psub [90] (su S)) \<and>
     pos01 10 (psub (sv S) [3/2]) \<and> pos01 10 (psub [11/5] (sv S)) \<and>
     pos01 10 (psub [200] (lev_p quartet_C quartet_A quartet_B (su S) (sv S))) \<and>
     \<not> gxb G \<and> gsg G = 1 \<and> gx0 G + gw G = 2573182866027703/70368744177664)"

lemma branch4_from_edge:
  assumes cert: "sgcert_ok A B rs gs"
    and bind: "branch4_binding A B (hd (map srun_of rs)) (last (map srun_of rs))
      (fst (last (map gcell_of gs)))"
    and orb: "quartet.orbit_on {t0..} a b"
    and r: "r \<in> {0..1}" and entry: "(a t0,b t0) = edge_point c2 c3 r"
  shows "((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_destination) at_top"
    and "\<exists>T\<ge>t0. 2573182866027703/70368744177664 < a T"
proof -
  let ?rs = "map srun_of rs"
  let ?R = "hd ?rs"
  let ?S = "last ?rs"
  let ?G = "fst (last (map gcell_of gs))"
  from bind have coefficients: "map rrt A = quartet_A" "map rrt B = quartet_B"
    and ends: "sp0 ?R = fst c2" "sq0 ?R = snd c2" "sdp ?R = fst c3 - fst c2" "sdq ?R = snd c3 - snd c2"
    and box: "pos01 10 (su ?S)" "pos01 10 (psub [90] (su ?S))"
      "pos01 10 (psub (sv ?S) [3/2])" "pos01 10 (psub [11/5] (sv ?S))"
      "pos01 10 (psub [200] (lev_p quartet_C quartet_A quartet_B (su ?S) (sv ?S)))"
    and graph: "\<not> gxb ?G" "gsg ?G = 1" "gx0 ?G + gw ?G = 2573182866027703/70368744177664"
    by (simp_all add: branch4_binding_def)
  from r have rr: "0 \<le> r" "r \<le> 1" by simp_all
  have at: "a t0 = sp0 ?R + r * sdp ?R" "b t0 = sq0 ?R + r * sdq ?R"
    using entry by (simp_all add: ends edge_point_def Pair_inject algebra_simps)
  have through: "sladder_ok 10 quartet_A quartet_B ?rs"
    using sgcert_ladder[OF cert] unfolding coefficients .
  obtain T s where T: "t0 \<le> T" "0 \<le> s" "s \<le> 1"
    and atT: "a T = pev (su ?S) s" "b T = pev (sv ?S) s"
    using model.sladder_sound[OF through orb rr at] by blast
  have orbit: "quartet.orbit_on {T..} a b"
    by (rule quartet.orbit_on_subset[OF orb]) (use T in auto)
  have loc: "quartet.box_margin 0 90 (3/2) (11/5) (a T) (b T) < 0"
    using pos01_sound[OF box(1) T(2,3)] pos01_sound[OF box(2) T(2,3)]
      pos01_sound[OF box(3) T(2,3)] pos01_sound[OF box(4) T(2,3)]
    by (simp add: atT quartet.box_margin_neg)
  have sub: "quartet.L (a T) (b T) < 200"
    using pos01_sound[OF box(5) T(2,3)] by (simp add: atT)
  show "((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_destination) at_top"
    by (rule quartet_captured[OF orbit loc sub])
  show "\<exists>T\<ge>t0. 2573182866027703/70368744177664 < a T"
    using sgcert_reach[OF cert cert cert cert cert, unfolded coefficients, OF orb rr at]
    by (simp add: graph quartet.gcx_def)
qed

lemma branch4_head_conv:
  "hd (map f (concat ((x # xs) # rest))) \<equiv> f x"
  by simp

lemma branch4_last_step:
  "last (map f (concat (chunk # (x # xs) # rest))) \<equiv>
    last (map f (concat ((x # xs) # rest)))"
  by (simp add: last_map)

lemma branch4_last_base:
  "last (map f (concat [x # xs])) \<equiv> f (last (x # xs))"
  by (rule eq_reflection) (simp only: concat.simps append_Nil2; rule last_map; simp)

lemma branch4_graph_last:
  "fst (last (map gcell_of (g # gs))) \<equiv> fst (gcell_of (last (g # gs)))"
  by (rule eq_reflection, rule arg_cong[where f=fst], rule last_map) simp

local_setup \<open>
  fn lthy =>
    let
      val cert = @{thm branch4_ladder};
      val (_, [a, b, rs, gs]) = Term.strip_comb (HOLogic.dest_Trueprop (Thm.concl_of cert));
      val runs = \<^Const>\<open>map \<^typ>\<open>crun\<close> \<^typ>\<open>srun\<close>\<close> $ \<^Const>\<open>srun_of\<close> $ rs;
      val head = \<^Const>\<open>hd \<^typ>\<open>srun\<close>\<close> $ runs;
      val final = \<^Const>\<open>last \<^typ>\<open>srun\<close>\<close> $ runs;
      val graph = \<^term>\<open>\<lambda>gs. fst (last (map gcell_of gs))\<close> $ gs |> Envir.beta_norm;
      val goal = HOLogic.mk_Trueprop (\<^Const>\<open>branch4_binding\<close> $ a $ b $ head $ final $ graph);
      val head_conv = Conv.rewr_conv @{thm branch4_head_conv};
      fun final_conv ct =
        ((Conv.rewr_conv @{thm branch4_last_step} then_conv final_conv) else_conv
         (Conv.rewr_conv @{thm branch4_last_base} then_conv Conv.arg_conv Spong_Cert.last_conv)) ct;
      val fan_conv = Conv.combination_conv (Conv.arg_conv head_conv) final_conv;
      val graph_conv = Conv.rewr_conv @{thm branch4_graph_last} then_conv
        Conv.arg_conv (Conv.arg_conv Spong_Cert.last_conv);
      val eq = Conv.arg_conv (Conv.combination_conv fan_conv graph_conv) (Thm.cterm_of lthy goal);
      val reduced = Thm.rhs_of eq;
      val result = Code_Runtime.dynamic_holds_conv lthy reduced;
      val _ = if Thm.term_of (Thm.rhs_of result) aconv \<^prop>\<open>True\<close>
        then () else error "branch 4: model, launch edge or capture bounds do not match the ladder";
      val checked = Thm.equal_elim (Thm.symmetric result) @{thm TrueI};
      val bound = Thm.equal_elim (Thm.symmetric eq) checked;
    in snd (Local_Theory.note ((Binding.name "branch4_bound", []), [bound]) lthy) end
\<close>

theorem minimal_quartet_branch4:
  assumes orb: "quartet.orbit_on UNIV a b"
    and source: "((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_source) at_bot"
    and moving: "\<And>t. quartet.Fa (a t) (b t) \<noteq> 0 \<or> quartet.Fb (a t) (b t) \<noteq> 0"
    and oriented: "eventually (\<lambda>t. snd quartet_source < b t) at_bot"
  shows "((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_destination) at_top"
    and "\<exists>t T r. r \<in> {0..1} \<and> (a t,b t) = edge_point c2 c3 r \<and>
      t \<le> T \<and> 2573182866027703/70368744177664 < a T"
proof -
  have launch: "\<exists>t r. r \<in> {0..1} \<and> (a t,b t) = edge_point c2 c3 r"
    by (rule quartet_launch) (rule orb, rule source, rule moving, rule oriented)
  then obtain t r where r: "r \<in> {0..1}" and on: "(a t,b t) = edge_point c2 c3 r" by blast
  have forward: "quartet.orbit_on {t..} a b" by (rule quartet.orbit_on_subset[OF orb]) simp
  show "((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_destination) at_top"
    by (rule branch4_from_edge(1)[OF branch4_ladder branch4_bound forward r on])
  from branch4_from_edge(2)[OF branch4_ladder branch4_bound forward r on]
  show "\<exists>t T r. r \<in> {0..1} \<and> (a t,b t) = edge_point c2 c3 r \<and>
      t \<le> T \<and> 2573182866027703/70368744177664 < a T"
    using r on by blast
qed

end
