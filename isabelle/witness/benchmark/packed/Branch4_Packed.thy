theory Branch4_Packed
  imports Packed_Fan Spong_Branch4_Benchmark.Branch4_Benchmark
begin

external_file "../../../certificates/minimal-quartet-b4-0.branch.cert"

local_setup \<open>
  fn lthy =>
    let
      val path = Path.append
        (Resources.master_directory (Proof_Context.theory_of lthy))
        (Path.explode "../../../certificates/minimal-quartet-b4-0.branch.cert");
      val compute = @{computation_check
        terms: Trueprop fan_int scert_ok gcert_ok cseg_link cjoin_ok "0 :: int" "1 :: int"
          "2 :: int" "3 :: int" "-1 :: int"
        datatypes: fan_hex bool int integer dy rt harc piece crun gpiece cedge
          "rt list" "harc list" "piece list" "crun list" "gpiece list"};
      val evaluate = Spong_Cert.check_term_with compute;
      fun report name timing = writeln ("Packed / " ^ name ^ ": " ^ Timing.message timing);
      val (time, ladder) = Timing.timing (fn () =>
        Spong_Cert.check_parts_with_runs Spong_Packed_Fan.prepare evaluate report 2 lthy path) ();
      val _ = report "Complete ladder" time;

      fun final_conv ct =
        ((Conv.rewr_conv @{thm branch4_last_step} then_conv final_conv) else_conv
         (Conv.rewr_conv @{thm branch4_last_base} then_conv Conv.arg_conv Spong_Cert.last_conv)) ct;
      val endpoints = Conv.arg_conv (Conv.fun_conv
        (Conv.combination_conv (Conv.arg_conv (Conv.rewr_conv @{thm branch4_head_conv})) final_conv));
      val original = @{thm branch4_bound};
      val (head, _) = Term.strip_comb (HOLogic.dest_Trueprop (Thm.concl_of original));
      val (_, [a, b, rs, gs]) = Term.strip_comb (HOLogic.dest_Trueprop (Thm.concl_of ladder));
      val runs = \<^Const>\<open>map \<^typ>\<open>crun\<close> \<^typ>\<open>srun\<close>\<close> $ \<^Const>\<open>srun_of\<close> $ rs;
      val graph = \<^term>\<open>\<lambda>gs. fst (last (map gcell_of gs))\<close> $ gs |> Envir.beta_norm;
      val goal = HOLogic.mk_Trueprop (head $ a $ b $
        (\<^Const>\<open>hd \<^typ>\<open>srun\<close>\<close> $ runs) $
        (\<^Const>\<open>last \<^typ>\<open>srun\<close>\<close> $ runs) $ graph);
      val bound = Thm.equal_elim (Thm.symmetric (endpoints (Thm.cterm_of lthy goal)))
        (Thm.equal_elim (endpoints (Thm.cprop_of original)) original);
      val connection = @{thm branch4_connection_from_ladder} OF [ladder, bound];
      val _ =
        if Thm.eq_thm_prop (connection, @{thm minimal_quartet_branch4_integer_exists}) then ()
        else error "Packed replay produced a different connection proposition";
    in snd (Local_Theory.note ((Binding.name "minimal_quartet_branch4_packed_exists", []), [connection]) lthy) end
\<close>

thm_oracles minimal_quartet_branch4_packed_exists

end
