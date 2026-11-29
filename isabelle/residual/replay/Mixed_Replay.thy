theory Mixed_Replay
  imports Mixed_Connection "HOL-Library.Code_Target_Numeral"
begin

definition mx_chain_batch_ok where
  "mx_chain_batch_ok A B R Fs S \<longleftrightarrow> mx_chain_ok A B R Fs \<and> mx_chain_out R Fs = S"

definition mx_real_int :: "int \<Rightarrow> real" where
  "mx_real_int n = of_int n"

lemma mx_real_literals [code_computation_unfold]:
  "(0::real) = mx_real_int 0" "(1::real) = mx_real_int 1"
  "(numeral n :: real) = mx_real_int (numeral n)"
  by (simp_all add: mx_real_int_def)

text \<open>The session compiles the HOL checker once. Each invocation
  instantiates it with concrete certificate terms and proves its own goal.\<close>

method_setup mixed_eval = \<open>
  let
    val check = @{computation_check
      terms: Trueprop mx_chain_batch_ok mx_chain_ok mx_chain_out mx_capture_rung mx_split_ok
        Rat.of_int Ratreal "0::rat" "1::rat" "0::int" "1::int"
        Code_Target_Nat.natural "0::nat" "1::nat" mx_real_int
        Code_Target_Int.positive Code_Target_Int.negative
        "uminus :: real \<Rightarrow> real" "divide :: real \<Rightarrow> real \<Rightarrow> real"
      datatypes: bool num mx_fence mx_chart mx_cover "real list" "mx_fence list"
        "mx_fence list list" "real \<times> real" "point2 \<times> point2" mx_box};
  in
    Scan.succeed (fn ctxt => SIMPLE_METHOD'
      (CONVERSION (Conv.params_conv ~1 (Conv.concl_conv ~1 o check) ctxt)
        THEN' resolve_tac ctxt [TrueI]))
  end
\<close>

end
