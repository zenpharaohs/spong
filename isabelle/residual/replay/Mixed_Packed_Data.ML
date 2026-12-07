(* Decode typed certificate data and bind the checked batches to the replay theory. *)
structure Mixed_Packed_Data =
struct

fun load batches lthy =
  let
    val path = Path.append (Resources.master_directory (Proof_Context.theory_of lthy))
      (Path.basic "mixed_fences.data");
    val digits = Vector.fromList
      [\<^Const>\<open>PK_D0\<close>, \<^Const>\<open>PK_D1\<close>, \<^Const>\<open>PK_D2\<close>, \<^Const>\<open>PK_D3\<close>,
       \<^Const>\<open>PK_D4\<close>, \<^Const>\<open>PK_D5\<close>, \<^Const>\<open>PK_D6\<close>, \<^Const>\<open>PK_D7\<close>,
       \<^Const>\<open>PK_D8\<close>, \<^Const>\<open>PK_D9\<close>, \<^Const>\<open>PK_D10\<close>, \<^Const>\<open>PK_D11\<close>,
       \<^Const>\<open>PK_D12\<close>, \<^Const>\<open>PK_D13\<close>, \<^Const>\<open>PK_D14\<close>, \<^Const>\<open>PK_D15\<close>];
    val alphabet = "0123456789ABCDEF";
    val index = Inttab.make (map_index (fn (i,c) => (Char.ord c,i)) (String.explode alphabet));
    fun word s =
      let
        fun digit i rest =
          (case Inttab.lookup index (Char.ord (String.sub (s,i))) of
            SOME k => Vector.sub (digits,k) $ rest
          | NONE => error "Bad packed digit");
        fun small lo i rest =
          if i < lo then rest else small lo (i - 1) (digit i rest);
        (* Keep the HOL term shallow even for multi-thousand-digit coefficients. *)
        fun block lo hi =
          if hi - lo <= 32 then small lo (hi - 1) \<^Const>\<open>PK_End\<close>
          else
            let val mid = lo + (hi - lo) div 2
            in \<^Const>\<open>PK_Append\<close> $ block lo mid $ block mid hi end;
      in if s = "" then error "Missing packed integer" else block 0 (size s) end;
    val take_batch = Stable_Fence_Data.read_integer;
    fun row line =
      (case String.tokens Char.isSpace line of
        [] => NONE
      | batch :: words =>
          let
            val input = Unsynchronized.ref words;
            fun next () =
              (case !input of
                [] => error "Incomplete packed fence data"
              | x::xs => (input := xs; x));
            fun take_int () = Stable_Fence_Data.read_integer (next ());
            val capacity = length words;
            fun many n f =
              if n < 0 orelse n > capacity then error "Bad packed data count"
              else List.tabulate (n, fn _ => f ());
            fun pair_words c =
              let val a = word (next ()); val b = word (next ())
              in c $ a $ b end;
            fun rational () =
              (case next () of
                "D" => pair_words \<^Const>\<open>PG_Dyad\<close>
              | "R" => pair_words \<^Const>\<open>PG_Ratio\<close>
              | _ => error "Invalid packed rational");
            fun sign () =
              (case take_int () of
                1 => \<^Const>\<open>True\<close>
              | ~1 => \<^Const>\<open>False\<close>
              | _ => error "Invalid chart direction");
            fun chart () =
              (case next () of
                "A" => \<^Const>\<open>PG_A\<close> $ sign ()
              | "B" => \<^Const>\<open>PG_B\<close> $ sign ()
              | "O" =>
                  let val d = sign (); val k = rational (); val a = rational (); val b = rational ()
                  in \<^Const>\<open>PG_Oblique\<close> $ k $ d $ a $ b end
              | _ => error "Invalid packed chart");
            fun cover () =
              (case next () of
                "B" => \<^Const>\<open>MX_Box\<close>
              | "X" => let val a = cover (); val b = cover () in \<^Const>\<open>MX_X\<close> $ a $ b end
              | "Y" => let val a = cover (); val b = cover () in \<^Const>\<open>MX_Y\<close> $ a $ b end
              | _ => error "Invalid packed cover");
            fun polynomial () = HOLogic.mk_list \<^typ>\<open>pg_rat\<close> (many (take_int ()) rational);
            fun fence () =
              let val C = chart (); val x = rational (); val h = rational ();
                  val lo = polynomial (); val hi = polynomial (); val T = cover ();
                  val v = rational (); val w = rational ()
              in \<^Const>\<open>PG_Fence\<close> $ C $ x $ h $ lo $ hi $ T $ v $ w end;
            fun scaled_polynomial d =
              let val scale = word d; val n = take_int ()
              in HOLogic.mk_prod (scale, HOLogic.mk_list \<^typ>\<open>pk_word\<close>
                (many n (fn () => word (next ())))) end;
            fun cell () =
              (case next () of
                "S" => let val a = word (next ()); val b = word (next ())
                       in \<^Const>\<open>PK_Scale_Cell\<close> $ a $ b end
              | d => let val a = scaled_polynomial d; val b = scaled_polynomial (next ())
                     in \<^Const>\<open>PK_Cell\<close> $ a $ b end);
            fun row_entry () = let val g = fence (); val w = cell () in (g,w) end;
            fun payload () =
              let
                val count = take_int ();
                val _ = if count > 0 then () else error "Empty packed fence batch";
                val (gs, ws) = ListPair.unzip (many count row_entry)
              in
                (HOLogic.mk_list \<^typ>\<open>pg_fence\<close> gs, HOLogic.mk_list \<^typ>\<open>pk_cell\<close> ws)
              end;
            val rhs = payload ();
            val _ = if null (!input) then () else error "Extra packed fence data";
          in SOME (take_batch batch, rhs) end);
    val packet = map_filter row (split_lines (File.read path));
    val _ = if length packet = batches then () else error "Wrong number of packed fence batches";

    fun part_name i = "fence_part_" ^ string_of_int i;
    fun bind (i, (batch, (gs, ws))) ctxt =
      let
        val _ = if batch = i then () else error "Packed fence batch order mismatch";
        val part = part_name i;
        val rhs = \<^Const>\<open>pg_fences\<close> $ gs;
        val ((_, (_, eq)), ctxt') = Local_Theory.define
          ((Binding.name part, NoSyn), ((Binding.name (part ^ "_def"), []), rhs)) ctxt;
      in ((i, (part, gs, ws, eq)), ctxt') end;
    val (bound, ctx) = fold_map bind (map_index I packet) lthy;

    fun def name = Proof_Context.get_thm ctx (name ^ "_def");
    val Adef = def "A";
    val Bdef = def "B";
    val value = Thm.term_of o Thm.rhs_of o Local_Defs.meta_rewrite_rule ctx;
    fun prove (i, (part, gs, ws, Fdef)) =
      let
        val (R, rdefs) =
          if i = 0
          then let val v0 = def "v0"; val v1 = def "v1"
               in (HOLogic.mk_prod (value v0, value v1), [v0, v1]) end
          else let val prev = def (part_name (i - 1) ^ "_exit")
               in (value prev, [prev]) end;
        val Sdef = def (part ^ "_exit");
        val input = \<^Const>\<open>pg_batch_ok\<close> $ value Adef $ value Bdef $ R $ gs $ value Sdef $ ws;
        val checked =
          Spong_Packed_Geometry.accepted ctx (Thm.cterm_of ctx (HOLogic.mk_Trueprop input))
          handle ERROR err => error (part ^ ": " ^ err);
        val th = (@{thm pg_batch_sound} OF [checked])
          |> Local_Defs.fold ctx ([Adef, Bdef, Fdef, Sdef] @ rdefs)
          |> Local_Defs.unfold ctx [@{thm mx_chain_batch_ok_def}];
      in ((Binding.name (part ^ "_checked"), []), [th]) end;
  in fold (fn fact => snd o Local_Theory.note fact) (Par_List.map prove bound) ctx end;

end
