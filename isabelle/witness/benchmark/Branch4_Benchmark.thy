theory Branch4_Benchmark
  imports Spong_Fence_Witness.Fast_Sign Spong_ODE.Quartet_Connection
begin

(* Only the following computation uses these code equations. The reference
   computation was compiled in Certificate, before these equations existed. *)
declare [[code drop: sgood]]

lemma sgood_integer_code [code]:
  "sgood d A B la sg k c u v =
    (pos01 d (smul sg (pder (trv_p la u v))) \<and>
      (\<not> c \<or> (if k = 1 then cross_pos01 d A B u v 1
        else if k = -1 then cross_pos01 d A B u v (-1)
        else pos01 d (smul k (crs_p A B u v)))))"
  by (simp add: sgood_def cross_pos01_eq)

external_file "../../certificates/minimal-quartet-b4-0.branch.cert"

local_setup \<open>
  fn lthy =>
    let
      val compute = @{computation_check
        terms: Trueprop scert_ok gcert_ok cseg_link cjoin_ok
          "0 :: int" "1 :: int" "2 :: int" "3 :: int" "-1 :: int"
        datatypes: bool int integer dy rt harc piece crun gpiece cedge
          "rt list" "harc list" "piece list" "crun list" "gpiece list"};
      val path = Path.append
        (Resources.master_directory (Proof_Context.theory_of lthy))
        (Path.explode "../../certificates/minimal-quartet-b4-0.branch.cert");
      fun replay label evaluate =
        let
          fun report name timing = writeln (label ^ " / " ^ name ^ ": " ^ Timing.message timing);
          val (time, result) = Timing.timing
            (fn () => Spong_Cert.check_parts_with evaluate report 2 lthy path) ();
          val _ = report "Complete ladder" time;
        in result end;
      val fast = replay "Integer" (Spong_Cert.check_term_with compute);
      val _ =
        if Thm.eq_thm_prop (fast, @{thm branch4_ladder}) then ()
        else error "integer replay produced a different ladder proposition";
    in snd (Local_Theory.note ((Binding.name "branch4_integer_ladder", []), [fast]) lthy) end
\<close>

theorem branch4_connection_from_ladder:
  assumes ladder: "sgcert_ok A B rs gs"
    and binding: "branch4_binding A B (hd (map srun_of rs)) (last (map srun_of rs))
      (fst (last (map gcell_of gs)))"
  shows "\<exists>a b. quartet.orbit_on UNIV a b \<and>
    ((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_source) at_bot \<and>
    eventually (\<lambda>t. snd quartet_source < b t) at_bot \<and>
    ((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_destination) at_top \<and>
    (\<exists>t T r. r \<in> {0..1} \<and> (a t,b t) = edge_point c2 c3 r \<and>
      t \<le> T \<and> 2573182866027703/70368744177664 < a T)"
proof -
  from quartet_oriented_orbit obtain a b where orb: "quartet.orbit_on UNIV a b"
    and source: "((\<lambda>t. (a t,b t)) \<longlongrightarrow> quartet_source) at_bot"
    and moving: "\<And>t. quartet.Fa (a t) (b t) \<noteq> 0 \<or> quartet.Fb (a t) (b t) \<noteq> 0"
    and oriented: "eventually (\<lambda>t. snd quartet_source < b t) at_bot" by blast
  from quartet_launch[OF orb source moving oriented]
  obtain t r where r: "r \<in> {0..1}" and entry: "(a t,b t) = edge_point c2 c3 r" by blast
  have forward: "quartet.orbit_on {t..} a b"
    by (rule quartet.orbit_on_subset[OF orb]) simp
  note connected = branch4_from_edge[OF ladder binding forward r entry]
  from connected(2) obtain T where "t \<le> T" "2573182866027703/70368744177664 < a T" by blast
  with orb source oriented connected(1) r entry show ?thesis by blast
qed

lemmas minimal_quartet_branch4_integer_exists =
  branch4_connection_from_ladder[OF branch4_integer_ladder branch4_bound]

end
