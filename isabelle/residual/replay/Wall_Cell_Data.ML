(* Read proposed Taylor cells as typed HOL values. The checker proves their bounds. *)
structure Wall_Cell_Data =
struct

fun load name file lthy =
  let
    val path = Path.append (Resources.master_directory (Proof_Context.theory_of lthy))
      (Path.basic file)
    val numeral = HOLogic.mk_number \<^typ>\<open>int\<close>
    val tokens = map (String.tokens Char.isSpace) (split_lines (File.read path))
      |> filter_out null
    val integer = Stable_Fence_Data.read_integer
    fun cell b x m fields =
      let
        fun br n = \<^Const>\<open>scaled_rat\<close> $ numeral b $ numeral n
        fun ar n = \<^Const>\<open>scaled_rat\<close> $ numeral x $ numeral (m * n)
      in
        (case map integer fields of
          u :: h :: r :: g :: lo :: hi :: cs =>
            if length cs = 17 then
              list_comb (\<^Const>\<open>Wall_Cell\<close>,
                [br u, br h, HOLogic.mk_list \<^typ>\<open>real\<close> (map ar cs),
                 ar r, ar g, HOLogic.mk_prod (ar lo, ar hi)])
            else error "Invalid Taylor polynomial length"
        | _ => error "Incomplete wall cell")
      end
    val rhs =
      (case tokens of
        [b, x, m] :: rows =>
          if null rows then error "Empty Taylor chunk"
          else HOLogic.mk_list \<^typ>\<open>wall_cell\<close>
            (map (cell (integer b) (integer x) (integer m)) rows)
      | _ => error "Invalid Taylor chunk header")
    val ((_, (_, def)), lthy') =
      Local_Theory.define ((Binding.name name, NoSyn), ((Binding.empty, []), rhs)) lthy
  in Code.declare_default_eqns [(def, true)] lthy' end

end
