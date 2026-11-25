theory Packed_Fan
  imports Spong_Uphill.Certificate
begin

text \<open>
  Each hexadecimal digit occupies one unary constructor. The payload is a
  HOL term, and the decoder runs as part of the ordinary Isabelle evaluation.
  ML supplies the payload but does not assert its decoded value.
\<close>

datatype fan_hex = Hex_Zero
  | Hex_0 fan_hex | Hex_1 fan_hex | Hex_2 fan_hex | Hex_3 fan_hex |
  Hex_4 fan_hex | Hex_5 fan_hex | Hex_6 fan_hex | Hex_7 fan_hex |
  Hex_8 fan_hex | Hex_9 fan_hex | Hex_A fan_hex | Hex_B fan_hex |
  Hex_C fan_hex | Hex_D fan_hex | Hex_E fan_hex | Hex_F fan_hex

fun hex_value :: "fan_hex \<Rightarrow> integer \<Rightarrow> integer" where
  "hex_value Hex_Zero acc = acc"
| "hex_value (Hex_0 ds) acc = hex_value ds (16 * acc + 0)"
| "hex_value (Hex_1 ds) acc = hex_value ds (16 * acc + 1)"
| "hex_value (Hex_2 ds) acc = hex_value ds (16 * acc + 2)"
| "hex_value (Hex_3 ds) acc = hex_value ds (16 * acc + 3)"
| "hex_value (Hex_4 ds) acc = hex_value ds (16 * acc + 4)"
| "hex_value (Hex_5 ds) acc = hex_value ds (16 * acc + 5)"
| "hex_value (Hex_6 ds) acc = hex_value ds (16 * acc + 6)"
| "hex_value (Hex_7 ds) acc = hex_value ds (16 * acc + 7)"
| "hex_value (Hex_8 ds) acc = hex_value ds (16 * acc + 8)"
| "hex_value (Hex_9 ds) acc = hex_value ds (16 * acc + 9)"
| "hex_value (Hex_A ds) acc = hex_value ds (16 * acc + 10)"
| "hex_value (Hex_B ds) acc = hex_value ds (16 * acc + 11)"
| "hex_value (Hex_C ds) acc = hex_value ds (16 * acc + 12)"
| "hex_value (Hex_D ds) acc = hex_value ds (16 * acc + 13)"
| "hex_value (Hex_E ds) acc = hex_value ds (16 * acc + 14)"
| "hex_value (Hex_F ds) acc = hex_value ds (16 * acc + 15)"

fun hex_digits :: "fan_hex \<Rightarrow> integer list" where
  "hex_digits Hex_Zero = []"
| "hex_digits (Hex_0 ds) = 0 # hex_digits ds"
| "hex_digits (Hex_1 ds) = 1 # hex_digits ds"
| "hex_digits (Hex_2 ds) = 2 # hex_digits ds"
| "hex_digits (Hex_3 ds) = 3 # hex_digits ds"
| "hex_digits (Hex_4 ds) = 4 # hex_digits ds"
| "hex_digits (Hex_5 ds) = 5 # hex_digits ds"
| "hex_digits (Hex_6 ds) = 6 # hex_digits ds"
| "hex_digits (Hex_7 ds) = 7 # hex_digits ds"
| "hex_digits (Hex_8 ds) = 8 # hex_digits ds"
| "hex_digits (Hex_9 ds) = 9 # hex_digits ds"
| "hex_digits (Hex_A ds) = 10 # hex_digits ds"
| "hex_digits (Hex_B ds) = 11 # hex_digits ds"
| "hex_digits (Hex_C ds) = 12 # hex_digits ds"
| "hex_digits (Hex_D ds) = 13 # hex_digits ds"
| "hex_digits (Hex_E ds) = 14 # hex_digits ds"
| "hex_digits (Hex_F ds) = 15 # hex_digits ds"

fun positional_hex :: "integer list \<Rightarrow> integer" where
  "positional_hex [] = 0"
| "positional_hex (d # ds) = d * 16 ^ length ds + positional_hex ds"

lemma hex_value_positional:
  "hex_value ds acc = acc * 16 ^ length (hex_digits ds) + positional_hex (hex_digits ds)"
  by (induction ds arbitrary: acc) (simp_all add: algebra_simps)

definition fan_int :: "bool \<Rightarrow> fan_hex \<Rightarrow> int" where
  "fan_int negative ds = (let x = hex_value ds 0 in int_of_integer (if negative then -x else x))"

lemma fan_int_positional:
  "fan_int negative ds =
    int_of_integer (if negative then -positional_hex (hex_digits ds) else positional_hex (hex_digits ds))"
  by (simp add: fan_int_def hex_value_positional)

lemma fan_int_example: "fan_int True (Hex_1 (Hex_F Hex_Zero)) = -31"
  by (simp add: fan_int_def)

ML \<open>
structure Spong_Packed_Fan =
struct

val digits = Vector.fromList
  [\<^Const>\<open>Hex_0\<close>, \<^Const>\<open>Hex_1\<close>, \<^Const>\<open>Hex_2\<close>, \<^Const>\<open>Hex_3\<close>,
   \<^Const>\<open>Hex_4\<close>, \<^Const>\<open>Hex_5\<close>, \<^Const>\<open>Hex_6\<close>, \<^Const>\<open>Hex_7\<close>,
   \<^Const>\<open>Hex_8\<close>, \<^Const>\<open>Hex_9\<close>, \<^Const>\<open>Hex_A\<close>, \<^Const>\<open>Hex_B\<close>,
   \<^Const>\<open>Hex_C\<close>, \<^Const>\<open>Hex_D\<close>, \<^Const>\<open>Hex_E\<close>, \<^Const>\<open>Hex_F\<close>];

fun pack n =
  let
    fun hex 0 acc = acc
      | hex k acc = hex (k div 16) (Vector.sub (digits, k mod 16) $ acc);
  in \<^Const>\<open>fan_int\<close> $ (if n < 0 then \<^Const>\<open>True\<close> else \<^Const>\<open>False\<close>) $ hex (Int.abs n) \<^Const>\<open>Hex_Zero\<close> end;

(* Preserve short numerals and the boundary runs used in the link proofs. *)
fun replace (t as f $ x) =
      if fastype_of t = \<^typ>\<open>int\<close> then
        let val (_, n) = HOLogic.dest_number t;
        in if Int.abs n < 256 then t else pack n end
      else replace f $ replace x
  | replace t = t;

fun prepare (first :: second :: rest) =
      first :: map replace (take (length rest) (second :: rest)) @ [List.last (second :: rest)]
  | prepare runs = runs;

end;
\<close>

end
