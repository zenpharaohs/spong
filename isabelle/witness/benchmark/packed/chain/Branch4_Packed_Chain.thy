theory Branch4_Packed_Chain
  imports Spong_Branch4_Packed.Branch4_Packed Packed_Fan_Base32
begin

definition packed_chunk_ok where
  "packed_chunk_ok A B cs h l =
    (scert_ok A B cs \<and> link_run (hd cs) = h \<and> link_run (last cs) = l)"

definition fan_transport_probe :: "rt list \<Rightarrow> rt list \<Rightarrow> crun list \<Rightarrow> crun \<Rightarrow> crun \<Rightarrow> bool" where
  "fan_transport_probe A B cs h l =
    (link_run (hd cs) = h \<and> link_run (last cs) = l)"

definition packed_chain_ok where
  "packed_chain_ok A B css h l =
    (css \<noteq> [] \<and> chunks_ok A B css \<and>
      link_run (hd (hd css)) = h \<and> link_run (last (last css)) = l)"

lemma packed_chain_one:
  "packed_chunk_ok A B cs h l \<Longrightarrow> packed_chain_ok A B [cs] h l"
  by (simp add: packed_chunk_ok_def packed_chain_ok_def)

lemma packed_chain_cons:
  assumes c: "packed_chunk_ok A B cs h l" and link: "cseg_link l h'"
    and rest: "packed_chain_ok A B css h' l'"
  shows "packed_chain_ok A B (cs # css) h l'"
proof -
  from rest obtain first more where css: "css = first # more"
    by (cases css) (auto simp: packed_chain_ok_def)
  have "cseg_link (last cs) (hd first)"
    using c link rest by (subst cseg_link_inputs)
      (simp add: css packed_chunk_ok_def packed_chain_ok_def)
  with c rest show ?thesis
    by (simp add: css packed_chunk_ok_def packed_chain_ok_def)
qed

lemma packed_chain_graph:
  assumes chain: "packed_chain_ok A B css h l" and graph: "gcert_ok A B gs NoEdge"
    and join: "cjoin_ok l (hd gs)"
  shows "sgcert_ok A B (concat css) gs"
proof -
  from chain have chunks: "chunks_ok A B css" and tail: "link_run (last (last css)) = l"
    by (simp_all add: packed_chain_ok_def)
  have join': "cjoin_ok (last (last css)) (hd gs)"
    using join tail by (subst cjoin_inputs) simp
  show ?thesis by (rule sgcert_chunks[OF chunks graph _ _ join']) (rule reflexive)+
qed

lemma packed_chain_ends:
  assumes chain: "packed_chain_ok A B css h l"
  shows "link_run (hd (concat css)) = h" and "link_run (last (concat css)) = l"
proof -
  from chain obtain cs rest where css: "css = cs # rest"
    by (cases css) (auto simp: packed_chain_ok_def)
  from chain have chunks: "chunks_ok A B css" by (simp add: packed_chain_ok_def)
  have "cs \<noteq> []" using scert_ne[OF chunks_hd] chunks unfolding css by blast
  then show "link_run (hd (concat css)) = h"
    using chain by (cases cs) (simp_all add: css packed_chain_ok_def)
  show "link_run (last (concat css)) = l"
    using chain chunks_sound[OF chunks] by (simp add: packed_chain_ok_def)
qed

lemma branch4_binding_strip:
  "branch4_binding A B
    (case R of SRun la sg _ p q dp dq u v \<Rightarrow> SRun la sg [] p q dp dq u v)
    (case S of SRun la sg _ p q dp dq u v \<Rightarrow> SRun la sg [] p q dp dq u v) G =
    branch4_binding A B R S G"
  by (cases R; cases S) (simp add: branch4_binding_def)

lemma branch4_binding_endpoints:
  "branch4_binding A B (endpoint_run (link_run r)) (endpoint_run (link_run s)) G =
    branch4_binding A B (srun_of r) (srun_of s) G"
proof -
  have "branch4_binding A B (endpoint_run r) (endpoint_run s) G =
      branch4_binding A B (srun_of r) (srun_of s) G"
    by (simp only: endpoint_run_eq branch4_binding_strip)
  then show ?thesis by (simp only: endpoint_link_run)
qed

lemma packed_chain_binding:
  assumes chain: "packed_chain_ok A B css h l"
    and bind: "branch4_binding A B (endpoint_run h) (endpoint_run l)
      (fst (last (map gcell_of gs)))"
  shows "branch4_binding A B (hd (map srun_of (concat css))) (last (map srun_of (concat css)))
    (fst (last (map gcell_of gs)))"
proof -
  from chain have "chunks_ok A B css" by (simp add: packed_chain_ok_def)
  from chunks_sound[OF this, THEN conjunct1, THEN scert_ne]
  have ne: "concat css \<noteq> []" .
  have "branch4_binding A B
      (endpoint_run (link_run (hd (concat css))))
      (endpoint_run (link_run (last (concat css)))) (fst (last (map gcell_of gs)))"
    using bind by (simp only: packed_chain_ends[OF chain])
  then show ?thesis
    by (simp only: hd_map[OF ne] last_map[OF ne] branch4_binding_endpoints)
qed

external_file "../../../../certificates/minimal-quartet-b4-0.branch.cert"

ML \<open>
structure Spong_Packed_Chain_Benchmark =
struct

val compute = @{computation_check
        terms: Trueprop fan_int fan_transport_probe packed_chunk_ok gcert_ok cseg_link cjoin_ok "hd :: gpiece list \<Rightarrow> gpiece"
          "0 :: int" "1 :: int" "2 :: int" "3 :: int" "-1 :: int"
        datatypes: fan_hex bool int integer dy rt harc piece crun gpiece cedge
          "rt list" "harc list" "piece list" "crun list" "gpiece list"};
val compute32 = @{computation_check
        terms: Trueprop fan_int32 packed_chunk_ok gcert_ok cseg_link cjoin_ok "hd :: gpiece list \<Rightarrow> gpiece"
          "0 :: int" "1 :: int" "2 :: int" "3 :: int" "-1 :: int"
        datatypes: fan_base32 bool int integer dy rt harc piece crun gpiece cedge
          "rt list" "harc list" "piece list" "crun list" "gpiece list"};

fun chunked limit counted =
  let
    fun go [] cur _ acc = rev (if null cur then acc else rev cur :: acc)
      | go ((r, n) :: rest) cur m acc =
          if not (null cur) andalso m + n > limit then go ((r, n) :: rest) [] 0 (rev cur :: acc)
          else go rest (r :: cur) (m + n) acc;
  in go counted [] 0 [] end;

fun replay label pack limit probe converter lthy =
    let
      val path = Path.append (Resources.master_directory (Proof_Context.theory_of lthy))
        (Path.explode "../../../../certificates/minimal-quartet-b4-0.branch.cert");
      fun check t = Spong_Cert.check_term_with converter lthy path (HOLogic.mk_Trueprop t);
      fun report phase time = writeln (label ^ " / " ^ phase ^ ": " ^ Timing.message time);
      fun phase label f =
        let val (time, result) = Timing.timing f ();
        in report label time; result end;

      (* These are candidate summaries. The chunk check proves their equality
         to the HOL projections before the link proofs use them. *)
      fun ends arcs =
        (case HOLogic.dest_list arcs of
          [] => arcs
        | x :: xs => HOLogic.mk_list \<^typ>\<open>harc\<close> [x, List.last (x :: xs)]);
      fun compact_piece t =
        (case Term.strip_comb t of
          (c, [a,b,d,e,r,l]) => list_comb (c, [a,b,d,e,ends r,ends l])
        | _ => raise TERM ("Packed piece", [t]));
      fun compact_run t =
        (case Term.strip_comb t of
          (c, [a,b,ps]) => c $ a $ b $
            HOLogic.mk_list \<^typ>\<open>piece\<close> (map compact_piece (HOLogic.dest_list ps))
        | _ => raise TERM ("Packed run", [t]));
      val start = Timing.start ();
      val (_, (a, b, counted, gs)) = phase "Read certificate" (fn () => Spong_Cert.read_gen 2 path);
      val graph = HOLogic.mk_list \<^typ>\<open>gpiece\<close> gs;
      fun prepare runs =
        let
          val packed = map pack runs;
          val cs = HOLogic.mk_list \<^typ>\<open>crun\<close> packed;
        in (cs, compact_run (hd packed), compact_run (List.last packed)) end;
      val chunks = phase "Prepare fan input" (fn () => map prepare (chunked limit counted));
      val _ = if null chunks orelse null gs then error "Empty packed branch certificate" else ();
      val pred = \<^Const>\<open>packed_chunk_ok\<close> $ a $ b;
      val checks = phase "Fan chunks" (fn () =>
        Par_List.map (fn (cs,h,l) => check (pred $ cs $ h $ l)) chunks);

      (* Assemble the chain over abstract chunks. Then substitute all of
         the packed terms at once and discharge the checked premises. *)
      val chunkT = \<^typ>\<open>crun list\<close>;
      val ct = Thm.cterm_of lthy;
      fun abstract_chunk (i, (_,h,l)) =
        let
          val name = "packed_chunk_" ^ string_of_int i;
          val premise = ct (HOLogic.mk_Trueprop (pred $ Free (name, chunkT) $ h $ l));
        in (name, h, l, premise) end;
      val abstract = map_index abstract_chunk chunks;
      fun links ((_,_,l,_) :: (rest as (_,h,_,_) :: _)) =
            (\<^Const>\<open>cseg_link\<close> $ l $ h) :: links rest
        | links _ = [];
      val lks = phase "Chunk links" (fn () => Par_List.map check (links abstract));
      fun assemble [(_,_,_,p)] [] = @{thm packed_chain_one} OF [Thm.assume p]
        | assemble ((_,_,_,p) :: rest) (lk :: lks) =
            @{thm packed_chain_cons} OF [Thm.assume p, lk, assemble rest lks]
        | assemble _ _ = error "Packed chain parts";
      val template = phase "Assemble fan theorem" (fn () => assemble abstract lks);
      val chain = phase "Instantiate packed chunks" (fn () =>
        let
          val names = map #1 abstract;
          val rule = fold_rev (Thm.implies_intr o #4) abstract template;
          val idx = Thm.maxidx_of rule + 1;
          val schematic = Thm.generalize (Names.empty, Names.make_set names) idx rule;
          fun argument th = th |> Thm.cprop_of |> Thm.dest_arg |>
            Thm.dest_fun |> Thm.dest_fun |> Thm.dest_arg;
          val args = Vars.make (map (fn name => ((name, idx), chunkT)) names ~~ map argument checks);
          val instantiated = Thm.instantiate (TVars.empty, args) schematic;
        in fold (fn th => fn rule => Thm.implies_elim rule th) checks instantiated end);
      val gth = phase "Graph cells" (fn () =>
        check (\<^Const>\<open>gcert_ok\<close> $ a $ b $ graph $ \<^Const>\<open>NoEdge\<close>));
      val (_,h,_,_) = hd abstract;
      val (_,_,l,_) = List.last abstract;
      val hd_graph = \<^Const>\<open>hd \<^typ>\<open>gpiece\<close>\<close> $ graph;
      val jth = phase "Fan-to-graph join" (fn () => check (\<^Const>\<open>cjoin_ok\<close> $ l $ hd_graph));
      val ladder = @{thm packed_chain_graph} OF [chain, gth, jth];
      val _ = report "Complete ladder" (Timing.result start);
      val goal = \<^Const>\<open>branch4_binding\<close> $ a $ b $
        (\<^Const>\<open>endpoint_run\<close> $ h) $ (\<^Const>\<open>endpoint_run\<close> $ l) $
        (\<^term>\<open>\<lambda>gs. fst (last (map gcell_of gs))\<close> $ graph |> Envir.beta_norm);
      val bound = phase "Connection binding" (fn () =>
        Spong_Cert.check_term_with Code_Runtime.dynamic_holds_conv lthy path (HOLogic.mk_Trueprop goal));
      val connection = @{thm branch4_connection_from_ladder} OF
        [ladder, @{thm packed_chain_binding} OF [chain, bound]];
      val _ = report "Complete connection" (Timing.result start);
      val _ = if probe then
        let
          val p = \<^Const>\<open>fan_transport_probe\<close> $ a $ b;
          val terms = map (fn (cs,h,l) => HOLogic.mk_Trueprop (p $ cs $ h $ l)) chunks;
          val certified = phase "Certify input terms" (fn () => Par_List.map (Thm.cterm_of lthy) terms);
          val _ = phase "Transport and summary checks" (fn () =>
            Par_List.map (fn ct =>
              if is_some (Spong_Cert.accepted_with converter lthy ct) then ()
              else error "Fan transport probe failed") certified);
        in () end
      else ();
      val reference = @{thm minimal_quartet_branch4_packed_exists};
      val _ =
        if Thm.eq_thm_prop (connection, reference) then ()
        else error "Packed chain replay produced a different connection proposition";
      fun oracles th = sort_distinct string_ord (map (fst o fst) (Thm_Deps.all_oracles [th]));
      val _ =
        if oracles connection = oracles reference then ()
        else error "Packed chain replay changed the oracle dependencies";
    in connection end;

end;
\<close>

local_setup \<open>
  fn lthy =>
    let
      open Spong_Packed_Chain_Benchmark;
      val reference = replay "Base 16, 400 arcs" Spong_Packed_Fan.replace 400 true compute lthy;
      val wide = replay "Base 32, 400 arcs" Spong_Packed_Base32.replace 400 false compute32 lthy;
      val smaller = replay "Base 32, 250 arcs" Spong_Packed_Base32.replace 250 false compute32 lthy;
      val facts = [((Binding.name "minimal_quartet_branch4_packed_chain_exists", []), [reference]),
        ((Binding.name "minimal_quartet_branch4_base32_exists", []), [wide]),
        ((Binding.name "minimal_quartet_branch4_base32_250_exists", []), [smaller])];
    in fold (fn fact => snd o Local_Theory.note fact) facts lthy end
\<close>


ML \<open>
structure Spong_Fan_Native_Timing =
struct

fun fields c t =
  (case Term.strip_comb t of
    (Const (d, _), args) => if c = d then args else raise TERM ("Direct fan constructor", [t])
  | _ => raise TERM ("Direct fan constructor", [t]));

fun integer t = @{code int_of_integer} (snd (HOLogic.dest_number t));

fun flag \<^Const_>\<open>True\<close> = true
  | flag \<^Const_>\<open>False\<close> = false
  | flag t = raise TERM ("Direct fan flag", [t]);

fun list decode = map decode o HOLogic.dest_list;

fun dy t =
  (case fields \<^const_name>\<open>Dy\<close> t of
    [m, e] => @{code Dy} (integer m, integer e)
  | _ => raise TERM ("Direct fan dyadic", [t]));

fun rt t =
  (case fields \<^const_name>\<open>Rt\<close> t of
    [n, d] => @{code Rt} (integer n, integer d)
  | _ => raise TERM ("Direct fan rational", [t]));

fun arc t =
  (case fields \<^const_name>\<open>HArc\<close> t of
    [a,b,c,d,e,f,g,h] => @{code HArc} (dy a, dy b, dy c, dy d, dy e, dy f, dy g, dy h)
  | _ => raise TERM ("Direct fan arc", [t]));

fun piece t =
  (case fields \<^const_name>\<open>Piece\<close> t of
    [a,b,c,d,r,l] => @{code Piece} (dy a, dy b, dy c, dy d, list arc r, list arc l)
  | _ => raise TERM ("Direct fan piece", [t]));

fun run t =
  (case fields \<^const_name>\<open>CRun\<close> t of
    [la, sg, ps] => @{code CRun} (flag la, flag sg, list piece ps)
  | _ => raise TERM ("Direct fan run", [t]));

fun run_benchmark ctxt =
  let
    val path = Path.append (Resources.master_directory (Proof_Context.theory_of ctxt))
      (Path.explode "../../../../certificates/minimal-quartet-b4-0.branch.cert");
    val (_, (a, b, counted, _)) = Spong_Cert.read_gen 2 path;
    fun phase label f =
      let val (time, result) = Timing.timing f ();
      in writeln ("Direct ML diagnostic / " ^ label ^ ": " ^ Timing.message time); result end;
    val a = list rt a;
    val b = list rt b;
    val inputs = phase "Prepare typed values" (fn () => Par_List.map
      (fn chunk =>
        let val runs = map run chunk;
        in (runs, @{code link_run} (hd runs), @{code link_run} (List.last runs)) end)
      (Spong_Cert.chunked counted));
    val _ = phase "Fan predicate without theorem" (fn () =>
      Par_List.map (fn (runs,h,l) =>
        if @{code packed_chunk_ok} a b runs h l then () else error "Direct fan diagnostic rejected")
        inputs);
  in () end;

end;
\<close>

local_setup \<open>fn lthy => (Spong_Fan_Native_Timing.run_benchmark lthy; lthy)\<close>

thm_oracles minimal_quartet_branch4_base32_250_exists

end
