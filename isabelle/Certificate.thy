(*  spong: a certificate as data, and the checker compiled once.  *)

theory Certificate
  imports Graph_Cell "HOL-Library.Code_Target_Numeral"
  keywords "spong_certificate" "spong_graph_certificate" :: thy_decl
begin

text \<open>
  A certificate of a ladder of fan pieces, as the backend hands the pieces
  back: integers only. A binary64 number is a mantissa and an exponent, a
  coefficient of the model is a numerator and a denominator, an arc is the
  eight numbers of its Hermite form, a piece is its box and the arcs of its two
  walls, and a run is its chart, the sign of its travel component and its
  pieces. The bands are made here, from the pieces, and given to \<open>ladder_ok\<close>.
\<close>

section \<open>The data\<close>

datatype dy = Dy int int

datatype rt = Rt int int

datatype harc = HArc dy dy dy dy dy dy dy dy

datatype piece = Piece dy dy dy dy "harc list" "harc list"

datatype crun = CRun bool bool "piece list"

fun rdy :: "dy \<Rightarrow> real" where
  "rdy (Dy m e) = (if 0 \<le> e then real_of_int m * 2 ^ nat e else real_of_int m / 2 ^ nat (- e))"

fun rrt :: "rt \<Rightarrow> real" where
  "rrt (Rt n d) = real_of_int n / real_of_int d"

text \<open>The cubic through $p_0$, $p_1$ with end derivatives $m_0$, $m_1$, as a coefficient list.\<close>

definition herm :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real list"
  where "herm p0 m0 p1 m1 = [p0, m0, 3 * (p1 - p0) - 2 * m0 - m1, 2 * (p0 - p1) + m0 + m1]"

fun arc_u :: "harc \<Rightarrow> real list" where
  "arc_u (HArc a0 b0 ma0 mb0 a1 b1 ma1 mb1) = herm (rdy a0) (rdy ma0) (rdy a1) (rdy ma1)"

fun arc_v :: "harc \<Rightarrow> real list" where
  "arc_v (HArc a0 b0 ma0 mb0 a1 b1 ma1 mb1) = herm (rdy b0) (rdy mb0) (rdy b1) (rdy mb1)"

section \<open>From pieces to bands\<close>

text \<open>
  A wall of the run: the arcs of that side of every piece, in order, each with
  the number and the box of its piece.
\<close>

type_synonym warc = "nat \<times> box \<times> real list \<times> real list"

fun piece_wall :: "bool \<Rightarrow> nat \<times> piece \<Rightarrow> warc list" where
  "piece_wall right (k, Piece x0 x1 y0 y1 R L) =
    map (\<lambda>h. (k, Box (rdy x0) (rdy x1) (rdy y0) (rdy y1), arc_u h, arc_v h)) (if right then R else L)"

definition wall :: "bool \<Rightarrow> piece list \<Rightarrow> warc list"
  where "wall right ps = concat (map (piece_wall right) (zip [0..<length ps] ps))"

text \<open>
  The bands, top down: each ends at the higher of the two levels at which its
  arcs end, and has the box of the later of its two pieces. \<open>rh\<close> says that the
  right wall is the one with the larger lateral coordinate.
\<close>

fun mk :: "real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> warc list \<Rightarrow> warc list
    \<Rightarrow> (box \<times> band) list" where
  "mk C pA pB rh t [] ls = []"
| "mk C pA pB rh t (r # rs) [] = []"
| "mk C pA pB rh t ((kr, Xr, fr, gr) # rs) ((kl, Xl, fl, gl) # ls) =
    (let er = lev_at C pA pB (pev fr 1) (pev gr 1); el = lev_at C pA pB (pev fl 1) (pev gl 1);
         X = (if kl \<le> kr then Xr else Xl);
         B = (if rh then Band t (max er el) fr gr fl gl else Band t (max er el) fl gl fr gr)
     in (X, B) # (if el < er then mk C pA pB rh er rs ((kl, Xl, fl, gl) # ls)
        else if er < el then mk C pA pB rh el ((kr, Xr, fr, gr) # rs) ls
        else mk C pA pB rh er rs ls))"

definition mk_run :: "real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> piece list
    \<Rightarrow> (box \<times> band) list"
  where "mk_run C pA pB la sg ps = (case (wall True ps, wall False ps) of
      ((kr, Xr, fr, gr) # rs, (kl, Xl, fl, gl) # ls) \<Rightarrow>
        mk C pA pB (0 < sg * (if la then 1 else - 1))
          (min (lev_at C pA pB (pev fr 0) (pev gr 0)) (lev_at C pA pB (pev fl 0) (pev gl 0)))
          ((kr, Xr, fr, gr) # rs) ((kl, Xl, fl, gl) # ls)
    | _ \<Rightarrow> [])"

section \<open>The check\<close>

fun run_of :: "real \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> crun \<Rightarrow> run" where
  "run_of C pA pB (CRun la sp ps) =
    Run la (if sp then 1 else - 1) (mk_run C pA pB la (if sp then 1 else - 1) ps)"

definition cert_ok :: "rt list \<Rightarrow> rt list \<Rightarrow> rt \<Rightarrow> crun list \<Rightarrow> bool"
  where "cert_ok A B C rs = ladder_ok 10 (map rrt A) (map rrt B) (rrt C)
    (map (run_of (rrt C) (map rrt A) (map rrt B)) rs)"

lemma cert_ladder: "cert_ok A B C rs \<Longrightarrow>
    ladder_ok 10 (map rrt A) (map rrt B) (rrt C) (map (run_of (rrt C) (map rrt A) (map rrt B)) rs)"
  by (simp add: cert_ok_def)

text \<open>
  What an accepted certificate proves: \<open>ladder_sound\<close> for the runs made from
  its pieces.
\<close>

lemmas cert_sound = model.ladder_sound[OF cert_ladder]

text \<open>And the orbit does go below the bottom level of the last piece.\<close>

lemmas cert_reach = model.ladder_reach[OF cert_ladder]

section \<open>Graph cells\<close>

text \<open>
  A graph piece as the backend hands it back: the chart ($x$ is $b$, or $a$),
  its two vertices $(a, b)$, the slopes $dy/dx$ of $h$ at them, and the
  rationals $t_{in}$, $e_{in}$, $e_{out}$. With $t = t_{in} + (1 - t_{in}) s$
  the cell is $x = x_0 + t\,(x_1 - x_0)$, $|y - h| \le e_{in} + (e_{out} -
  e_{in}) s$, $h$ the Hermite cubic in $t$.
\<close>

datatype gpiece = GPiece bool dy dy dy dy dy dy rt rt rt dy dy

text \<open>
  The last two numbers are an interval of $b$ that holds the cell and on which
  $B\,N$ keeps one sign: the cell is free of critical points.
\<close>

fun gcell_of :: "gpiece \<Rightarrow> gcell \<times> real \<times> real" where
  "gcell_of (GPiece xb a0 b0 a1 b1 s0 s1 tin ein eout jlo jhi) =
    (let x0 = rdy (if xb then b0 else a0); x1 = rdy (if xb then b1 else a1);
         y0 = rdy (if xb then a0 else b0); y1 = rdy (if xb then a1 else b1);
         dx = x1 - x0; t = rrt tin; rest = 1 - t;
         hs = pcomp (herm y0 (rdy s0 * dx) y1 (rdy s1 * dx)) [t, rest];
         es = [rrt ein, rrt eout - rrt ein]
     in (GCell xb (if 0 < rest * dx then 1 else - 1) (x0 + t * dx) (rest * dx)
          (padd hs es) (psub hs es), rdy jlo, rdy jhi))"

definition gcert_ok :: "rt list \<Rightarrow> rt list \<Rightarrow> gpiece list \<Rightarrow> bool"
  where "gcert_ok A B gs = gchain_free 10 (map rrt A) (map rrt B) (map gcell_of gs)"

lemma gcert_free: "gcert_ok A B gs \<Longrightarrow> gchain_free 10 (map rrt A) (map rrt B) (map gcell_of gs)"
  by (simp add: gcert_ok_def)

lemma gcert_chain: "gcert_ok A B gs \<Longrightarrow>
    gchain_ok 10 (map rrt A) (map rrt B) (map fst (map gcell_of gs))"
  by (simp add: gcert_ok_def gchain_free_def)

text \<open>
  What an accepted file proves: an orbit in the first cell is in the cells
  until it has passed the exit rung of the last (\<open>gcert_sound\<close>), and it does
  pass it (\<open>gcert_reach\<close>).
\<close>

lemmas gcert_sound = model.gchain_sound[OF gcert_chain]

lemmas gcert_reach = model.gfree_reach[OF gcert_free]

section \<open>Compiled once\<close>

text \<open>
  The checker as a computation: generated and compiled when this theory is
  loaded. A certificate is then a term, built in ML from a file of integers and
  handed to the compiled code; no theory text is involved. The command
  \<open>spong_certificate\<close> \<open>name = file\<close> reads a file and, if \<open>cert_ok\<close> evaluates to
  \<open>True\<close> on it, records that as the theorem \<open>name\<close>.

  File: integers separated by white space. The number of coefficients of $A$
  and that many pairs numerator, denominator; the same for $B$; the pair for
  $C$; the number of runs; for each run \<open>la sp\<close> (0 or 1 each: lateral
  coordinate $a$, travel component positive) and the number of pieces; for each
  piece four binary64 numbers (the box: $a$ low, high, $b$ low, high), the
  number of right arcs and eight binary64 numbers for each, and the same for
  the left arcs. A binary64 number is the pair mantissa, exponent. A run that
  follows a change of chart begins, on the wall whose joint node is the lower
  one, with the last arc of the piece before.

  \<open>spong_graph_certificate\<close> does the same for a chain of graph pieces. File:
  the coefficients of $A$ and of $B$ as above; the number of pieces; for each
  piece 0 or 1 ($x$ is $b$), six binary64 numbers ($a$, $b$ of the first
  vertex, of the second, the two slopes), the three pairs numerator,
  denominator of $t_{in}$, $e_{in}$, $e_{out}$, and two binary64 numbers, the
  interval of $b$ on which $B\,N$ keeps one sign.
\<close>

ML \<open>
structure Spong_Cert =
struct

val check = @{computation_check
  terms: Trueprop cert_ok gcert_ok
    "0 :: int" "1 :: int" "2 :: int" "3 :: int" "-1 :: int"
  datatypes: bool int integer dy rt harc piece crun gpiece
    "rt list" "harc list" "piece list" "crun list" "gpiece list"};

fun pint s =
  (case (if String.isPrefix "-" s
      then Option.map (fn n => ~ n) (Int.fromString (String.extract (s, 1, NONE)))
      else Int.fromString s) of
    SOME n => n
  | NONE => error ("spong certificate: not an integer: " ^ quote s));

val mk_int = HOLogic.mk_number \<^typ>\<open>int\<close>;

fun tokens path =
  let
    val toks = Unsynchronized.ref (map pint (String.tokens Char.isSpace (File.read path)));
    fun next () =
      (case ! toks of
        x :: xs => (toks := xs; x)
      | [] => error "spong certificate: unexpected end of file");
    fun finish () =
      if null (! toks) then () else error "spong certificate: text after the last piece";
  in (next, finish) end;

fun read_graph path =
  let
    val (next, finish) = tokens path;
    fun pair c () = let val x = next (); val y = next () in c $ mk_int x $ mk_int y end;
    val dy = pair \<^Const>\<open>Dy\<close>;
    val rt = pair \<^Const>\<open>Rt\<close>;
    fun times n f = List.tabulate (n, fn _ => f ());
    fun many f = let val n = next () in times n f end;
    fun flag () = (case next () of 0 => \<^Const>\<open>False\<close> | 1 => \<^Const>\<open>True\<close>
      | _ => error "spong certificate: flag not 0 or 1");
    fun piece () =
      let val xb = flag (); val ds = times 6 dy; val rs = times 3 rt; val js = times 2 dy
      in list_comb (\<^Const>\<open>GPiece\<close> $ xb, ds @ rs @ js) end;
    val A = many rt; val B = many rt;
    val gs = many piece;
    val _ = finish ();
  in
    HOLogic.mk_Trueprop (\<^Const>\<open>gcert_ok\<close> $ HOLogic.mk_list \<^typ>\<open>rt\<close> A $ HOLogic.mk_list \<^typ>\<open>rt\<close> B
      $ HOLogic.mk_list \<^typ>\<open>gpiece\<close> gs)
  end;

fun read path =
  let
    val toks = Unsynchronized.ref (map pint (String.tokens Char.isSpace (File.read path)));
    fun next () =
      (case ! toks of
        x :: xs => (toks := xs; x)
      | [] => error "spong certificate: unexpected end of file");
    fun pair c () = let val x = next (); val y = next () in c $ mk_int x $ mk_int y end;
    val dy = pair \<^Const>\<open>Dy\<close>;
    val rt = pair \<^Const>\<open>Rt\<close>;
    fun times n f = List.tabulate (n, fn _ => f ());
    fun many f = let val n = next () in times n f end;
    fun flag () = (case next () of 0 => \<^Const>\<open>False\<close> | 1 => \<^Const>\<open>True\<close>
      | _ => error "spong certificate: flag not 0 or 1");
    fun harc () = list_comb (\<^Const>\<open>HArc\<close>, times 8 dy);
    fun piece () =
      let val b = times 4 dy; val R = many harc; val L = many harc
      in list_comb (\<^Const>\<open>Piece\<close>, b) $ HOLogic.mk_list \<^typ>\<open>harc\<close> R $ HOLogic.mk_list \<^typ>\<open>harc\<close> L end;
    fun run () =
      let val la = flag (); val sp = flag (); val ps = many piece
      in \<^Const>\<open>CRun\<close> $ la $ sp $ HOLogic.mk_list \<^typ>\<open>piece\<close> ps end;
    val A = many rt; val B = many rt; val C = rt ();
    val rs = many run;
    val _ = if null (! toks) then () else error "spong certificate: text after the last run";
  in
    HOLogic.mk_Trueprop (\<^Const>\<open>cert_ok\<close> $ HOLogic.mk_list \<^typ>\<open>rt\<close> A $ HOLogic.mk_list \<^typ>\<open>rt\<close> B $ C
      $ HOLogic.mk_list \<^typ>\<open>crun\<close> rs)
  end;

(*the computation is a conversion: to "True" if the check says so, the identity otherwise*)
fun accepted ctxt ct =
  let val eq = check ctxt ct in
    if Thm.term_of (Thm.rhs_of eq) aconv \<^prop>\<open>True\<close>
    then SOME (Thm.equal_elim (Thm.symmetric eq) @{thm TrueI})
    else NONE
  end;

fun check_term ctxt path t =
  (case accepted ctxt (Thm.cterm_of ctxt t) of
    SOME th => th
  | NONE => error ("spong certificate: not accepted: " ^ Path.print path));

fun check_file ctxt path = check_term ctxt path (read path);

fun check_graph_file ctxt path = check_term ctxt path (read_graph path);

fun command keyword comment check =
  Outer_Syntax.local_theory keyword comment
    (Parse.binding -- (\<^keyword>\<open>=\<close> |-- Parse.path) >> (fn (b, file) => fn lthy =>
      let
        val dir = Resources.master_directory (Proof_Context.theory_of lthy);
        val th = check lthy (Path.append dir (Path.explode file));
      in #2 (Local_Theory.note ((b, []), [th]) lthy) end));

val _ = command \<^command_keyword>\<open>spong_certificate\<close>
  "check a certificate file of fan pieces with the compiled checker" check_file;

val _ = command \<^command_keyword>\<open>spong_graph_certificate\<close>
  "check a certificate file of graph pieces with the compiled checker" check_graph_file;

end
\<close>

end
