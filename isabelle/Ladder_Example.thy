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
  before.
\<close>

spong_graph_certificate slow = "certificates/normal-linear-ripple-d5-graph.cert"

lemmas slow_orbit = gcert_sound[OF slow]

lemmas slow_reach = gcert_reach[OF slow]

text \<open>
  \<open>turn\<close> and \<open>slow\<close> rest on the kernel and on the checker as compiled code
  (the oracle of the code generator's computations).
\<close>

end
