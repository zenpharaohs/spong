(*  spong: stretches of real ladders, read from certificate files and checked
    by the compiled checker: fan pieces across a change of chart, and a chain
    of graph pieces.  *)

theory Ladder_Example
  imports Certificate
begin

text \<open>
  near-slide-d2, unstable branch 11, the last six fan pieces of its ladder
  (cells 192 to 197): four in the chart with lateral coordinate $a$, then two
  in the chart with lateral coordinate $b$. The file was written by
  \<^verbatim>\<open>scripts/ladder_certificate.py\<close> from the pieces, boxes and ties the backend
  handed back.
\<close>

spong_certificate turn = "certificates/near-slide-d2-b11-turn.cert"

text \<open>What the accepted file proves about every orbit of the model.\<close>

lemmas turn_orbit = cert_sound[OF turn]

lemmas turn_reach = cert_reach[OF turn]

text \<open>
  normal-linear-ripple-d5, the first twelve graph pieces of the ladder launched
  from its first saddle, in the chart with $x = b$: each continues the one
  before, and the first holds the exit edge of the launch block.
\<close>

spong_graph_certificate slow = "certificates/normal-linear-ripple-d5-graph.cert"

lemmas slow_orbit = gcert_sound[OF slow]

lemmas slow_reach = gcert_reach[OF slow]

text \<open>The chain is entered through the exit edge of the launch block at the saddle.\<close>

lemmas slow_enter = gcert_enter[OF slow slow]

text \<open>
  \<open>turn\<close> and \<open>slow\<close> rest on the kernel and on the checker as compiled code
  (the oracle of the code generator's computations).
\<close>

section \<open>Fan pieces read with straight rungs\<close>

text \<open>
  Six fan pieces of branch 0 of \<open>minimal-quartet\<close>, three before and three
  after a change of chart, read in the charts of their boxes (\<open>Straight\<close>):
  144 arcs. The certificate has the same layout as the one of the first
  section, without the arc that the reading with level rungs puts in front of
  the second run. An orbit that is on the straight segment between the first
  two wall vertices is later on the segment between the last two.
\<close>

spong_straight_certificate bend = "certificates/minimal-quartet-b0-bend.cert"

lemmas bend_through = scert_sound[OF bend]

text \<open>
  The end of the same branch: its last three fan pieces (291 arcs) and the
  thirteen graph pieces that follow them to the end of the ladder. The boxes
  of the bands are made by the checker. An orbit that is on the segment between
  the first wall vertices of the three fan pieces passes the exit rung of the
  last graph cell.
\<close>

spong_branch_certificate tail = "certificates/minimal-quartet-b0-tail.cert"

lemmas tail_reach = sgcert_reach[OF tail tail tail tail tail]

end
