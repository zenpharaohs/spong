(* Read integer cells as typed terms. Their geometry and links are checked by HOL. *)
structure Stable_Fence_Data =
struct

fun read_integer s =
  let
    val digits = if String.isPrefix "-" s then String.extract (s, 1, NONE) else s
  in
    if digits <> "" andalso CharVector.all Char.isDigit digits then
      (case Int.fromString s of SOME n => n | NONE => error "Invalid fence integer")
    else error "Invalid fence integer"
  end

fun load lthy =
  let
    val path = Path.append (Resources.master_directory (Proof_Context.theory_of lthy))
      (Path.basic "stable_fences.data")
    fun cells [] = []
      | cells ns =
          let val (row, rest) = chop 12 ns
          in
            if length row = 12 then
              list_comb (\<^Const>\<open>SCell\<close>, map (HOLogic.mk_number \<^typ>\<open>int\<close>) row)
                :: cells rest
            else error "Incomplete fence cell"
          end
    fun declare line context =
      (case String.tokens Char.isSpace line of
        [] => context
      | name :: ns =>
          let
            val rhs = HOLogic.mk_list \<^typ>\<open>scaled_ascent_cell\<close> (cells (map read_integer ns))
            val ((_, (_, def)), context') =
              Local_Theory.define ((Binding.name name, NoSyn), ((Binding.empty, []), rhs)) context
          in Code.declare_default_eqns [(def, true)] context' end)
  in fold declare (split_lines (File.read path)) lthy end

end
