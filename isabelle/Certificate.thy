(*  spong: a certificate as data, and the checker compiled once.  *)

theory Certificate
  imports Straight "HOL-Library.Code_Target_Numeral"
  keywords "spong_certificate" "spong_graph_certificate" "spong_straight_certificate"
    "spong_branch_certificate" :: thy_decl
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

section \<open>The same pieces read with straight rungs\<close>

text \<open>
  A run in the chart of its boxes (\<open>Straight\<close>). The segment between the two
  first wall vertices is put in front of the wall that starts later in the
  travel coordinate, and the segment between the two last vertices behind the
  wall that ends first, without a crossing test. The bands are the stretches
  between the travel coordinates at which arcs end. A band gets a box of its
  own, made here: the hull of the B\'ezier points of its two arcs, a little
  wider. Nothing has to be proved about that box: the tests of the band are
  made on it, whatever it is. The boxes in the file are not used.
\<close>

type_synonym sarc = "nat \<times> box \<times> bool \<times> real list \<times> real list"

definition pc :: "real list \<Rightarrow> nat \<Rightarrow> real"
  where "pc p i = (if i < length p then p ! i else 0)"

definition bez4 :: "real list \<Rightarrow> real list"
  where "bez4 p = [pc p 0, pc p 0 + pc p 1 / 3, pc p 0 + 2 * pc p 1 / 3 + pc p 2 / 3,
    pc p 0 + pc p 1 + pc p 2 + pc p 3]"

definition sbox :: "real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> real list \<Rightarrow> box"
  where "sbox f g f' g' =
    (let us = bez4 f @ bez4 f'; vs = bez4 g @ bez4 g';
         a0 = fold min us (hd us); a1 = fold max us (hd us);
         b0 = fold min vs (hd vs); b1 = fold max vs (hd vs);
         w = max (a1 - a0) (b1 - b0);
         ma = (a1 - a0) / 8 + w / 64; mb = (b1 - b0) / 8 + w / 64
     in Box (a0 - ma) (a1 + ma) (b0 - mb) (b1 + mb))"

fun smk :: "bool \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> sarc list \<Rightarrow> sarc list \<Rightarrow> scell list" where
  "smk la sg rh t [] ls = []"
| "smk la sg rh t (r # rs) [] = []"
| "smk la sg rh t ((kr, Xr, cr, fr, gr) # rs) ((kl, Xl, cl, fl, gl) # ls) =
    (let er = pev (trv_p la fr gr) 1; el = pev (trv_p la fl gl) 1;
         e = (if sg * er \<le> sg * el then er else el);
         X = sbox fr gr fl gl;
         c = (if rh then SCell X cr cl (Band t e fr gr fl gl) else SCell X cl cr (Band t e fl gl fr gr))
     in c # (if sg * er < sg * el then smk la sg rh er rs ((kl, Xl, cl, fl, gl) # ls)
        else if sg * el < sg * er then smk la sg rh el ((kr, Xr, cr, fr, gr) # rs) ls
        else smk la sg rh er rs ls))"

fun srun_of :: "crun \<Rightarrow> srun" where
  "srun_of (CRun la sp ps) =
    (let sg = (if sp then 1 else - 1); rh = (0 < sg * (if la then 1 else - 1));
         R = map (\<lambda>(k, X, f, g). (k, X, True, f, g)) (wall True ps);
         L = map (\<lambda>(k, X, f, g). (k, X, True, f, g)) (wall False ps)
     in if R = [] \<or> L = [] then SRun la sg [] 0 0 0 0 [] [] else
       (let (kr, Xr, cr, fr, gr) = hd R; (kl, Xl, cl, fl, gl) = hd L;
            (ke, Xe, ce, fe, ge) = last R; (kf, Xf, cf, ff, gf) = last L;
            r0p = pev fr 0; r0q = pev gr 0; l0p = pev fl 0; l0q = pev gl 0;
            tr = (if la then r0q else r0p); tl = (if la then l0q else l0p);
            rfirst = (sg * tr < sg * tl); lfirst = (sg * tl < sg * tr);
            p0 = (if rfirst then r0p else l0p); q0 = (if rfirst then r0q else l0q);
            dp = (if rfirst then l0p - r0p else r0p - l0p);
            dq = (if rfirst then l0q - r0q else r0q - l0q);
            S = (kr, Xr, True, [p0, dp], [q0, dq]);
            rEp = pev fe 1; rEq = pev ge 1; lEp = pev ff 1; lEq = pev gf 1;
            te = (if la then rEq else rEp); tf = (if la then lEq else lEp);
            rends = (sg * te < sg * tf); lends = (sg * tf < sg * te);
            u = (if rends then [rEp, lEp - rEp] else [lEp, rEp - lEp]);
            v = (if rends then [rEq, lEq - rEq] else [lEq, rEq - lEq]);
            S' = (ke, Xe, False, u, v);
            R2 = (if lfirst then [S] else []) @ R @ (if rends then [S'] else []);
            L2 = (if rfirst then [S] else []) @ L @ (if lends then [S'] else [])
        in SRun la sg (smk la sg rh (if rfirst then tr else tl) R2 L2) p0 q0 dp dq u v))"

definition scert_ok :: "rt list \<Rightarrow> rt list \<Rightarrow> crun list \<Rightarrow> bool"
  where "scert_ok A B rs = sladder_ok 10 (map rrt A) (map rrt B) (map srun_of rs)"

lemma scert_ladder: "scert_ok A B rs \<Longrightarrow> sladder_ok 10 (map rrt A) (map rrt B) (map srun_of rs)"
  by (simp add: scert_ok_def)

text \<open>
  What an accepted certificate proves: an orbit that is on the segment between
  the first wall vertices of the first run is later on the segment between the
  last wall vertices of the last run.
\<close>

lemmas scert_sound = model.sladder_sound[OF scert_ladder]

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

text \<open>The edge the chain is entered through, if it is: two points $(a, b)$.\<close>

datatype cedge = NoEdge | Edge dy dy dy dy

fun edge_ok :: "gcell \<Rightarrow> cedge \<Rightarrow> bool" where
  "edge_ok G NoEdge = True"
| "edge_ok G (Edge a0 b0 a1 b1) = gedge 10 G (rdy a0) (rdy b0) (rdy a1) (rdy b1)"

definition gcert_ok :: "rt list \<Rightarrow> rt list \<Rightarrow> gpiece list \<Rightarrow> cedge \<Rightarrow> bool"
  where "gcert_ok A B gs e = (gchain_free 10 (map rrt A) (map rrt B) (map gcell_of gs)
    \<and> edge_ok (fst (hd (map gcell_of gs))) e)"

lemma gcert_free: "gcert_ok A B gs e \<Longrightarrow> gchain_free 10 (map rrt A) (map rrt B) (map gcell_of gs)"
  by (simp add: gcert_ok_def)

lemma gcert_chain: "gcert_ok A B gs e \<Longrightarrow>
    gchain_ok 10 (map rrt A) (map rrt B) (map fst (map gcell_of gs))"
  by (simp add: gcert_ok_def gchain_free_def)

lemma gcert_edge: "gcert_ok A B gs (Edge a0 b0 a1 b1) \<Longrightarrow>
    gedge 10 (fst (hd (map gcell_of gs))) (rdy a0) (rdy b0) (rdy a1) (rdy b1)"
  by (simp add: gcert_ok_def)

text \<open>
  What an accepted file proves: an orbit in the first cell is in the cells
  until it has passed the exit rung of the last (\<open>gcert_sound\<close>), and it does
  pass it (\<open>gcert_reach\<close>).
\<close>

lemmas gcert_sound = model.gchain_sound[OF gcert_chain]

lemmas gcert_reach = model.gfree_reach[OF gcert_free]

text \<open>With an edge: an orbit that is on the edge passes the exit rung of the last cell.\<close>

lemmas gcert_enter = model.gedge_reach[OF gcert_free gcert_edge]

section \<open>Fan runs handed to a chain of graph cells\<close>

text \<open>
  Runs read with straight rungs, then a chain of graph pieces: the segment the
  last run is left through has to lie in the first cell of the chain.
\<close>

definition sgcert_ok :: "rt list \<Rightarrow> rt list \<Rightarrow> crun list \<Rightarrow> gpiece list \<Rightarrow> bool"
  where "sgcert_ok A B rs gs = (let x = last (map srun_of rs) in
    sladder_ok 10 (map rrt A) (map rrt B) (map srun_of rs)
    \<and> gchain_free 10 (map rrt A) (map rrt B) (map gcell_of gs)
    \<and> su x = [pc (su x) 0, pc (su x) 1] \<and> sv x = [pc (sv x) 0, pc (sv x) 1]
    \<and> gedge 10 (fst (hd (map gcell_of gs))) (pc (su x) 0) (pc (sv x) 0)
        (pc (su x) 0 + pc (su x) 1) (pc (sv x) 0 + pc (sv x) 1))"

lemma sgcert_ladder: "sgcert_ok A B rs gs \<Longrightarrow> sladder_ok 10 (map rrt A) (map rrt B) (map srun_of rs)"
  by (simp add: sgcert_ok_def Let_def)

lemma sgcert_su: "sgcert_ok A B rs gs \<Longrightarrow> su (last (map srun_of rs))
    = [pc (su (last (map srun_of rs))) 0, pc (su (last (map srun_of rs))) 1]"
  by (simp add: sgcert_ok_def Let_def)

lemma sgcert_sv: "sgcert_ok A B rs gs \<Longrightarrow> sv (last (map srun_of rs))
    = [pc (sv (last (map srun_of rs))) 0, pc (sv (last (map srun_of rs))) 1]"
  by (simp add: sgcert_ok_def Let_def)

lemma sgcert_free: "sgcert_ok A B rs gs \<Longrightarrow> gchain_free 10 (map rrt A) (map rrt B) (map gcell_of gs)"
  by (simp add: sgcert_ok_def Let_def)

lemma sgcert_edge: "sgcert_ok A B rs gs \<Longrightarrow> gedge 10 (fst (hd (map gcell_of gs)))
    (pc (su (last (map srun_of rs))) 0) (pc (sv (last (map srun_of rs))) 0)
    (pc (su (last (map srun_of rs))) 0 + pc (su (last (map srun_of rs))) 1)
    (pc (sv (last (map srun_of rs))) 0 + pc (sv (last (map srun_of rs))) 1)"
  by (simp add: sgcert_ok_def Let_def)

text \<open>
  An orbit that is on the segment between the first wall vertices of the first
  run passes the exit rung of the last graph cell.
\<close>

lemmas sgcert_reach =
  model.sladder_graph[OF sgcert_ladder sgcert_su sgcert_sv sgcert_free sgcert_edge]

section \<open>A certificate checked in parts\<close>

text \<open>
  Runs join at the segments they share, so a long certificate can be checked
  as several short ones and one small test between neighbours. The parts are
  independent computations: the memory each needs is bounded, and they can run
  side by side.
\<close>

definition cseg_link :: "crun \<Rightarrow> crun \<Rightarrow> bool"
  where "cseg_link r r' = seg_link (srun_of r) (srun_of r')"

text \<open>
  A chunk boundary needs only the first and last arcs on each wall.
  Keep the certificate data undecoded until those arcs have been selected.
\<close>

type_synonym raw_warc = "nat \<times> dy \<times> dy \<times> dy \<times> dy \<times> harc"

fun raw_piece_wall :: "bool \<Rightarrow> nat \<times> piece \<Rightarrow> raw_warc list" where
  "raw_piece_wall right (k, Piece x0 x1 y0 y1 R L) =
    map (\<lambda>h. (k, x0, x1, y0, y1, h)) (if right then R else L)"

definition raw_wall :: "bool \<Rightarrow> piece list \<Rightarrow> raw_warc list" where
  "raw_wall right ps = concat (map (raw_piece_wall right) (zip [0..<length ps] ps))"

fun raw_arc :: "raw_warc \<Rightarrow> harc" where
  "raw_arc (_, _, _, _, _, h) = h"

fun decode_wall_arc :: "raw_warc \<Rightarrow> warc" where
  "decode_wall_arc (k, x0, x1, y0, y1, h) =
    (k, Box (rdy x0) (rdy x1) (rdy y0) (rdy y1), arc_u h, arc_v h)"

lemma decode_piece_wall:
  "piece_wall right p = map decode_wall_arc (raw_piece_wall right p)"
proof -
  obtain k q where p: "p = (k,q)" by (cases p) auto
  show ?thesis unfolding p by (cases q) (simp add: map_map comp_def)
qed

lemma decode_wall:
  "wall side ps = map decode_wall_arc (raw_wall side ps)"
proof -
  have wall: "piece_wall side = (\<lambda>p. map decode_wall_arc (raw_piece_wall side p))"
    by (rule ext, rule decode_piece_wall)
  show ?thesis by (simp add: wall_def raw_wall_def map_concat map_map wall comp_def)
qed

definition ordered_segment :: "bool \<Rightarrow> real \<Rightarrow> real \<times> real \<Rightarrow> real \<times> real
    \<Rightarrow> real \<times> real \<times> real \<times> real" where
  "ordered_segment la sg a b =
    (let (x,y) = a; (u,v) = b
    in if sg * (if la then y else x) < sg * (if la then v else u)
       then (x,y,u-x,v-y) else (u,v,x-u,y-v))"

definition raw_wall_point :: "real \<Rightarrow> raw_warc \<Rightarrow> real \<times> real" where
  "raw_wall_point t a = (pev (arc_u (raw_arc a)) t, pev (arc_v (raw_arc a)) t)"

fun endpoint_run :: "crun \<Rightarrow> srun" where
  "endpoint_run (CRun la sp ps) =
    (let sg = (if sp then 1 else -1); R = raw_wall True ps; L = raw_wall False ps
    in if R = [] \<or> L = [] then SRun la sg [] 0 0 0 0 [] []
    else
      (let (p,q,dp,dq) = ordered_segment la sg (raw_wall_point 0 (hd R)) (raw_wall_point 0 (hd L));
           (u,v,du,dv) = ordered_segment la sg (raw_wall_point 1 (last R)) (raw_wall_point 1 (last L))
       in SRun la sg [] p q dp dq [u,du] [v,dv]))"

lemma endpoint_run_eq:
  "endpoint_run r = (case srun_of r of SRun la sg _ p q dp dq u v \<Rightarrow> SRun la sg [] p q dp dq u v)"
proof (cases r)
  case (CRun la sp ps)
  let ?R = "raw_wall True ps"
  let ?L = "raw_wall False ps"
  show ?thesis
  proof (cases "?R = [] \<or> ?L = []")
    case True
    then show ?thesis by (simp add: CRun decode_wall Let_def)
  next
    case False
    then have nonempty: "?R \<noteq> []" "?L \<noteq> []" by simp_all
    obtain kr xr0 xr1 yr0 yr1 ar where rh: "hd ?R = (kr,xr0,xr1,yr0,yr1,ar)"
      by (metis prod_cases5 prod.exhaust)
    obtain kl xl0 xl1 yl0 yl1 al where lh: "hd ?L = (kl,xl0,xl1,yl0,yl1,al)"
      by (metis prod_cases5 prod.exhaust)
    obtain ke xe0 xe1 ye0 ye1 ae where re: "last ?R = (ke,xe0,xe1,ye0,ye1,ae)"
      by (metis prod_cases5 prod.exhaust)
    obtain kf xf0 xf1 yf0 yf1 af where le: "last ?L = (kf,xf0,xf1,yf0,yf1,af)"
      by (metis prod_cases5 prod.exhaust)
    show ?thesis
      using nonempty
      by (simp add: CRun decode_wall Let_def hd_map last_map rh lh re le
          raw_wall_point_def ordered_segment_def split: if_splits)
  qed
qed

declare [[code drop: cseg_link]]

lemma cseg_link_endpoints [code]:
  "cseg_link r q = seg_link (endpoint_run r) (endpoint_run q)"
  by (cases "srun_of r"; cases "srun_of q")
    (simp add: cseg_link_def endpoint_run_eq seg_link_def)

fun chunks_ok :: "rt list \<Rightarrow> rt list \<Rightarrow> crun list list \<Rightarrow> bool" where
  "chunks_ok A B [] = False"
| "chunks_ok A B [cs] = scert_ok A B cs"
| "chunks_ok A B (cs # cs' # r) = (scert_ok A B cs \<and> cseg_link (last cs) (hd cs') \<and> chunks_ok A B (cs' # r))"

lemma scert_ne: "scert_ok A B cs \<Longrightarrow> cs \<noteq> []"
  by (auto simp: scert_ok_def)

lemma chunks_hd: "chunks_ok A B (cs # r) \<Longrightarrow> scert_ok A B cs"
  by (cases r) simp_all

lemma chunks_sound:
  "chunks_ok A B css \<Longrightarrow> scert_ok A B (concat css) \<and> last (concat css) = last (last css)"
proof (induction css)
  case Nil
  then show ?case by simp
next
  case (Cons cs css)
  note IH = Cons.IH and pr = Cons.prems
  show ?case
  proof (cases css)
    case Nil
    with pr show ?thesis by simp
  next
    case (Cons cs' r)
    from pr Cons have c: "scert_ok A B cs" and lk: "cseg_link (last cs) (hd cs')"
      and rest: "chunks_ok A B css" by simp_all
    from IH[OF rest] have r1: "scert_ok A B (concat css)"
      and r2: "last (concat css) = last (last css)" by simp_all
    from chunks_hd[OF rest[unfolded Cons]] have ne': "cs' \<noteq> []" by (rule scert_ne)
    have ne: "cs \<noteq> []" by (rule scert_ne[OF c])
    have nec: "concat css \<noteq> []" by (rule scert_ne[OF r1])
    have hdc: "hd (concat css) = hd cs'" using Cons ne' by simp
    have "sladder_ok 10 (map rrt A) (map rrt B) (map srun_of cs @ map srun_of (concat css))"
      by (rule model.sladder_append)
        (use c r1 lk ne nec hdc in \<open>simp_all add: scert_ok_def cseg_link_def last_map hd_map\<close>)
    then have "scert_ok A B (concat (cs # css))" by (simp add: scert_ok_def)
    moreover have "last (concat (cs # css)) = last (last (cs # css))"
      using nec r2 Cons by simp
    ultimately show ?thesis by simp
  qed
qed

lemma chunks_scert: "chunks_ok A B css \<Longrightarrow> scert_ok A B (concat css)"
  by (simp add: chunks_sound)

lemma chunksI1: "scert_ok A B cs \<Longrightarrow> chunks_ok A B [cs]"
  by simp

lemma chunksI2: "scert_ok A B cs \<Longrightarrow> cseg_link x y \<Longrightarrow> last cs \<equiv> x \<Longrightarrow> hd cs' \<equiv> y
    \<Longrightarrow> chunks_ok A B (cs' # r) \<Longrightarrow> chunks_ok A B (cs # cs' # r)"
  by simp

text \<open>The last run and the first graph cell: the exit segment lies in the cell.\<close>

definition cjoin_ok :: "crun \<Rightarrow> gpiece \<Rightarrow> bool"
  where "cjoin_ok r g = (let x = srun_of r in
    su x = [pc (su x) 0, pc (su x) 1] \<and> sv x = [pc (sv x) 0, pc (sv x) 1]
    \<and> gedge 10 (fst (gcell_of g)) (pc (su x) 0) (pc (sv x) 0)
        (pc (su x) 0 + pc (su x) 1) (pc (sv x) 0 + pc (sv x) 1))"

declare [[code drop: cjoin_ok]]

lemma cjoin_ok_endpoints [code]:
  "cjoin_ok r g = (let x = endpoint_run r in
    su x = [pc (su x) 0, pc (su x) 1] \<and> sv x = [pc (sv x) 0, pc (sv x) 1]
    \<and> gedge 10 (fst (gcell_of g)) (pc (su x) 0) (pc (sv x) 0)
        (pc (su x) 0 + pc (su x) 1) (pc (sv x) 0 + pc (sv x) 1))"
  by (cases "srun_of r") (simp add: cjoin_ok_def endpoint_run_eq Let_def)

text \<open>
  Before checking a link, discard interior arcs from its input term as well
  as from its evaluation. This keeps large Hermite numerals out of the link
  computation altogether.
\<close>

fun keep_ends :: "'a list \<Rightarrow> 'a list" where
  "keep_ends [] = []"
| "keep_ends (a # as) = [a, last (a # as)]"

definition same_ends :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "same_ends xs ys =
    ((xs = []) = (ys = []) \<and> (xs \<noteq> [] \<longrightarrow> hd xs = hd ys \<and> last xs = last ys))"

lemma same_ends_Nil [simp]: "same_ends [] []"
  by (simp add: same_ends_def)

lemma same_ends_append:
  "same_ends a b \<Longrightarrow> same_ends x y \<Longrightarrow> same_ends (a @ x) (b @ y)"
  by (cases a; cases b; cases x; cases y) (simp_all add: same_ends_def last_append)

lemma map_keep_ends:
  "same_ends (map f (keep_ends xs)) (map f xs)"
  by (cases xs) (simp_all add: same_ends_def last_map)

fun link_piece :: "piece \<Rightarrow> piece" where
  "link_piece (Piece a b c d R L) = Piece a b c d (keep_ends R) (keep_ends L)"

fun link_run :: "crun \<Rightarrow> crun" where
  "link_run (CRun la sg ps) = CRun la sg (map link_piece ps)"

lemma raw_piece_link_ends:
  "same_ends (raw_piece_wall side (k, link_piece p)) (raw_piece_wall side (k,p))"
  by (cases p) (simp_all add: map_keep_ends)

lemma raw_wall_link_ends:
  "same_ends (raw_wall side (map link_piece ps)) (raw_wall side ps)"
proof -
  have "same_ends
    (concat (map (\<lambda>(k,p). raw_piece_wall side (k,link_piece p)) tagged))
    (concat (map (raw_piece_wall side) tagged))" for tagged
    by (induction tagged) (auto intro: same_ends_append raw_piece_link_ends)
  then show ?thesis
    by (simp add: raw_wall_def zip_map2 map_map comp_def case_prod_unfold)
qed

lemma endpoint_link_run [simp]: "endpoint_run (link_run r) = endpoint_run r"
proof (cases r)
  case (CRun la sg ps)
  have r: "same_ends (raw_wall True (map link_piece ps)) (raw_wall True ps)"
    and l: "same_ends (raw_wall False (map link_piece ps)) (raw_wall False ps)"
    by (rule raw_wall_link_ends)+
  show ?thesis
    using r l by (cases "raw_wall True ps = []"; cases "raw_wall False ps = []")
      (simp_all add: CRun same_ends_def Let_def)
qed

lemma cseg_link_inputs: "cseg_link r q = cseg_link (link_run r) (link_run q)"
  by (simp add: cseg_link_endpoints)

lemma cjoin_inputs: "cjoin_ok r g = cjoin_ok (link_run r) g"
  by (simp add: cjoin_ok_endpoints)

lemma sgcert_chunks:
  assumes ch: "chunks_ok A B css" and g: "gcert_ok A B gs NoEdge"
    and la: "last (last css) \<equiv> r" and hg: "hd gs \<equiv> g" and j: "cjoin_ok r g"
  shows "sgcert_ok A B (concat css) gs"
proof -
  from chunks_sound[OF ch] have s: "scert_ok A B (concat css)"
    and l: "last (concat css) = r" using la by simp_all
  have ne: "concat css \<noteq> []" by (rule scert_ne[OF s])
  from g have fr: "gchain_free 10 (map rrt A) (map rrt B) (map gcell_of gs)" by (simp add: gcert_ok_def)
  then have "gs \<noteq> []" by (auto simp: gchain_free_def)
  then have h: "hd (map gcell_of gs) = gcell_of g" using hg by (simp add: hd_map)
  have lm: "last (map srun_of (concat css)) = srun_of r" using ne l by (simp add: last_map)
  from j s fr show ?thesis unfolding sgcert_ok_def cjoin_ok_def Let_def lm h
    by (simp add: scert_ok_def)
qed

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

  \<open>spong_straight_certificate\<close> takes a file of the same layout and checks it
  with \<open>scert_ok\<close>, the reading with straight rungs; the runs then hold the
  arcs of their own pieces only.

  \<open>spong_branch_certificate\<close> takes such a file followed by the number of graph
  pieces and the pieces, as below without the last line, and checks it with
  \<open>sgcert_ok\<close>.

  \<open>spong_graph_certificate\<close> does the same for a chain of graph pieces. File:
  the coefficients of $A$ and of $B$ as above; the number of pieces; for each
  piece 0 or 1 ($x$ is $b$), six binary64 numbers ($a$, $b$ of the first
  vertex, of the second, the two slopes), the three pairs numerator,
  denominator of $t_{in}$, $e_{in}$, $e_{out}$, and two binary64 numbers, the
  interval of $b$ on which $B\,N$ keeps one sign; then 0, or 1 and four
  binary64 numbers, the two points $(a, b)$ of the edge the chain is entered
  through.
\<close>

ML \<open>
structure Spong_Cert =
struct

val check = @{computation_check
  terms: Trueprop cert_ok gcert_ok scert_ok sgcert_ok cseg_link cjoin_ok
    "0 :: int" "1 :: int" "2 :: int" "3 :: int" "-1 :: int"
  datatypes: bool int integer dy rt harc piece crun gpiece cedge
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
    val edge = (case next () of 0 => \<^Const>\<open>NoEdge\<close>
      | 1 => list_comb (\<^Const>\<open>Edge\<close>, times 4 dy)
      | _ => error "spong certificate: edge flag not 0 or 1");
    val _ = finish ();
  in
    HOLogic.mk_Trueprop (\<^Const>\<open>gcert_ok\<close> $ HOLogic.mk_list \<^typ>\<open>rt\<close> A $ HOLogic.mk_list \<^typ>\<open>rt\<close> B
      $ HOLogic.mk_list \<^typ>\<open>gpiece\<close> gs $ edge)
  end;

fun read_gen kind path =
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
    val arcs = Unsynchronized.ref 0;
    fun harc () = (arcs := ! arcs + 1; list_comb (\<^Const>\<open>HArc\<close>, times 8 dy));
    fun piece () =
      let val b = times 4 dy; val R = many harc; val L = many harc
      in list_comb (\<^Const>\<open>Piece\<close>, b) $ HOLogic.mk_list \<^typ>\<open>harc\<close> R $ HOLogic.mk_list \<^typ>\<open>harc\<close> L end;
    fun run () =
      let val n0 = ! arcs; val la = flag (); val sp = flag (); val ps = many piece
      in (\<^Const>\<open>CRun\<close> $ la $ sp $ HOLogic.mk_list \<^typ>\<open>piece\<close> ps, ! arcs - n0) end;
    val A = many rt; val B = many rt; val C = rt ();
    val counted = many run;
    val rs = map #1 counted;
    fun gpiece () =
      let val xb = flag (); val ds = times 6 dy; val qs = times 3 rt; val js = times 2 dy
      in list_comb (\<^Const>\<open>GPiece\<close> $ xb, ds @ qs @ js) end;
    val gs = if kind = 2 then many gpiece else [];
    val _ = if null (! toks) then () else error "spong certificate: text after the last piece";
    val whole =
    HOLogic.mk_Trueprop
      (if kind = 2 then
        \<^Const>\<open>sgcert_ok\<close> $ HOLogic.mk_list \<^typ>\<open>rt\<close> A $ HOLogic.mk_list \<^typ>\<open>rt\<close> B
          $ HOLogic.mk_list \<^typ>\<open>crun\<close> rs $ HOLogic.mk_list \<^typ>\<open>gpiece\<close> gs
      else if kind = 1 then
        \<^Const>\<open>scert_ok\<close> $ HOLogic.mk_list \<^typ>\<open>rt\<close> A $ HOLogic.mk_list \<^typ>\<open>rt\<close> B
          $ HOLogic.mk_list \<^typ>\<open>crun\<close> rs
      else
        \<^Const>\<open>cert_ok\<close> $ HOLogic.mk_list \<^typ>\<open>rt\<close> A $ HOLogic.mk_list \<^typ>\<open>rt\<close> B $ C
          $ HOLogic.mk_list \<^typ>\<open>crun\<close> rs)
  in (whole, (HOLogic.mk_list \<^typ>\<open>rt\<close> A, HOLogic.mk_list \<^typ>\<open>rt\<close> B, counted, gs)) end;

val read = #1 o read_gen 0;
val read_straight = #1 o read_gen 1;
val read_branch = #1 o read_gen 2;

(*the computation is a conversion: to "True" if the check says so, the identity otherwise*)
fun accepted_with compute ctxt ct =
  let val eq = compute ctxt ct in
    if Thm.term_of (Thm.rhs_of eq) aconv \<^prop>\<open>True\<close>
    then SOME (Thm.equal_elim (Thm.symmetric eq) @{thm TrueI})
    else NONE
  end;

fun check_term_with compute ctxt path t =
  (case accepted_with compute ctxt (Thm.cterm_of ctxt t) of
    SOME th => th
  | NONE => error ("spong certificate: not accepted: " ^ Path.print path));

val check_term = check_term_with check;

fun check_file ctxt path = check_term ctxt path (read path);

fun check_graph_file ctxt path = check_term ctxt path (read_graph path);

(*a certificate of the straight reading in parts of about this many arcs*)
val chunk_arcs = 400;

fun chunked counted =
  let
    fun go [] cur _ acc = rev (if null cur then acc else rev cur :: acc)
      | go ((r, n) :: rest) cur m acc =
          if not (null cur) andalso m + n > chunk_arcs then go ((r, n) :: rest) [] 0 (rev cur :: acc)
          else go rest (r :: cur) (m + n) acc;
  in go counted [] 0 [] end;

val last1 = @{lemma "last [x] \<equiv> x" by simp};
val last2 = @{lemma "last (x # y # ys) \<equiv> last (y # ys)" by simp};
val hd1 = @{lemma "hd (y # ys) \<equiv> y" by simp};
fun last_conv ct = (Conv.rewr_conv last1 else_conv (Conv.rewr_conv last2 then_conv last_conv)) ct;

fun check_parts_with_runs prepare evaluate report kind ctxt path =
  let
    fun phase name f =
      let val (timing, result) = Timing.timing f ();
      in report name timing; result end;
    val (_, (A, B, counted, gs)) = phase "Read certificate" (fn () => read_gen kind path);
    val _ = if null counted then error ("spong certificate: no run: " ^ Path.print path) else ();
    val crunT = \<^typ>\<open>crun\<close>;
    val chunks = phase "Prepare fan input" (fn () =>
      map prepare (chunked counted));
    val terms = map (HOLogic.mk_list crunT) chunks;
    fun prove t = evaluate ctxt path (HOLogic.mk_Trueprop t);
    val ths = phase "Fan chunks" (fn () =>
      Par_List.map (fn cs => prove (\<^Const>\<open>scert_ok\<close> $ A $ B $ cs)) terms);
    val trim = Simplifier.rewrite
      (ctxt |> put_simpset HOL_basic_ss
        |> Simplifier.add_simps (@{thms link_run.simps link_piece.simps list.map keep_ends.simps} @
          [last1, last2]));
    fun prove_link law compact t =
      let
        val rewrite = Conv.rewr_conv law then_conv compact;
        val eq = Conv.arg_conv rewrite (Thm.cterm_of ctxt (HOLogic.mk_Trueprop t));
        val small = evaluate ctxt path (Thm.term_of (Thm.rhs_of eq));
      in Thm.equal_elim (Thm.symmetric eq) small end;
    fun links (c :: (rest as c' :: _)) =
          prove_link @{thm cseg_link_inputs[THEN eq_reflection]}
            (Conv.combination_conv (Conv.arg_conv trim) trim)
            (\<^Const>\<open>cseg_link\<close> $ List.last c $ hd c') :: links rest
      | links _ = [];
    val lks = phase "Chunk links" (fn () => links chunks);
    val ct = Thm.cterm_of ctxt;
    fun lastT T t = Const (\<^const_name>\<open>last\<close>, HOLogic.listT T --> T) $ t;
    fun hdT T t = Const (\<^const_name>\<open>hd\<close>, HOLogic.listT T --> T) $ t;
    fun go [(_, th)] [] = @{thm chunksI1} OF [th]
      | go ((cs, th) :: (rest as (cs', _) :: _)) (lk :: more) =
          @{thm chunksI2} OF [th, lk, last_conv (ct (lastT crunT cs)),
            Conv.rewr_conv hd1 (ct (hdT crunT cs')), go rest more]
      | go _ _ = error "spong certificate: parts";
    val all = phase "Assemble fan theorem" (fn () => go (terms ~~ ths) lks);
  in
    if kind = 1 then @{thm chunks_scert} OF [all]
    else
      let
        val gT = \<^typ>\<open>gpiece\<close>;
        val _ = if null gs then error ("spong certificate: no graph piece: " ^ Path.print path) else ();
        val gl = HOLogic.mk_list gT gs;
        val gth = phase "Graph cells" (fn () =>
          prove (\<^Const>\<open>gcert_ok\<close> $ A $ B $ gl $ \<^Const>\<open>NoEdge\<close>));
        val jth = phase "Fan-to-graph join" (fn () =>
          prove_link @{thm cjoin_inputs[THEN eq_reflection]}
            (Conv.combination_conv (Conv.arg_conv trim) Conv.all_conv)
            (\<^Const>\<open>cjoin_ok\<close> $ List.last (List.last chunks) $ hd gs));
        val css = HOLogic.mk_list (HOLogic.listT crunT) terms;
        val la = (Conv.arg_conv last_conv then_conv last_conv)
          (ct (lastT crunT (lastT (HOLogic.listT crunT) css)));
      in @{thm sgcert_chunks} OF [all, gth, la, Conv.rewr_conv hd1 (ct (hdT gT gl)), jth] end
  end;

val check_parts_with = check_parts_with_runs I;
val check_parts = check_parts_with check_term (K (K ()));

val check_straight_file = check_parts 1;

val check_branch_file = check_parts 2;

fun command keyword comment check =
  Outer_Syntax.local_theory keyword comment
    (Parse.binding -- (\<^keyword>\<open>=\<close> |-- Parse.path) >> (fn (b, file) => fn lthy =>
      let
        val dir = Resources.master_directory (Proof_Context.theory_of lthy);
        val th = check lthy (Path.append dir (Path.explode file));
      in #2 (Local_Theory.note ((b, []), [th]) lthy) end));

val _ = command \<^command_keyword>\<open>spong_certificate\<close>
  "check a certificate file of fan pieces with the compiled checker" check_file;

val _ = command \<^command_keyword>\<open>spong_straight_certificate\<close>
  "check a certificate file of fan pieces, read with straight rungs" check_straight_file;

val _ = command \<^command_keyword>\<open>spong_branch_certificate\<close>
  "check a certificate file of fan pieces followed by graph pieces" check_branch_file;

val _ = command \<^command_keyword>\<open>spong_graph_certificate\<close>
  "check a certificate file of graph pieces with the compiled checker" check_graph_file;

end
\<close>

end
