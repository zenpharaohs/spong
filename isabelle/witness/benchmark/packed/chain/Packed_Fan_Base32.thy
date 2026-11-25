theory Packed_Fan_Base32
  imports Spong_Branch4_Packed.Packed_Fan
begin

text \<open>A wider radix trades fewer input term nodes for more constructors in the evaluator.\<close>

datatype fan_base32 = Digit_End
  | Digit_0 fan_base32 | Digit_1 fan_base32 | Digit_2 fan_base32 | Digit_3 fan_base32 |
  Digit_4 fan_base32 | Digit_5 fan_base32 | Digit_6 fan_base32 | Digit_7 fan_base32 |
  Digit_8 fan_base32 | Digit_9 fan_base32 | Digit_10 fan_base32 | Digit_11 fan_base32 |
  Digit_12 fan_base32 | Digit_13 fan_base32 | Digit_14 fan_base32 | Digit_15 fan_base32 |
  Digit_16 fan_base32 | Digit_17 fan_base32 | Digit_18 fan_base32 | Digit_19 fan_base32 |
  Digit_20 fan_base32 | Digit_21 fan_base32 | Digit_22 fan_base32 | Digit_23 fan_base32 |
  Digit_24 fan_base32 | Digit_25 fan_base32 | Digit_26 fan_base32 | Digit_27 fan_base32 |
  Digit_28 fan_base32 | Digit_29 fan_base32 | Digit_30 fan_base32 | Digit_31 fan_base32

fun base32_digits :: "fan_base32 \<Rightarrow> integer list" where
  "base32_digits Digit_End = []"
| "base32_digits (Digit_0 ds) = 0 # base32_digits ds"
| "base32_digits (Digit_1 ds) = 1 # base32_digits ds"
| "base32_digits (Digit_2 ds) = 2 # base32_digits ds"
| "base32_digits (Digit_3 ds) = 3 # base32_digits ds"
| "base32_digits (Digit_4 ds) = 4 # base32_digits ds"
| "base32_digits (Digit_5 ds) = 5 # base32_digits ds"
| "base32_digits (Digit_6 ds) = 6 # base32_digits ds"
| "base32_digits (Digit_7 ds) = 7 # base32_digits ds"
| "base32_digits (Digit_8 ds) = 8 # base32_digits ds"
| "base32_digits (Digit_9 ds) = 9 # base32_digits ds"
| "base32_digits (Digit_10 ds) = 10 # base32_digits ds"
| "base32_digits (Digit_11 ds) = 11 # base32_digits ds"
| "base32_digits (Digit_12 ds) = 12 # base32_digits ds"
| "base32_digits (Digit_13 ds) = 13 # base32_digits ds"
| "base32_digits (Digit_14 ds) = 14 # base32_digits ds"
| "base32_digits (Digit_15 ds) = 15 # base32_digits ds"
| "base32_digits (Digit_16 ds) = 16 # base32_digits ds"
| "base32_digits (Digit_17 ds) = 17 # base32_digits ds"
| "base32_digits (Digit_18 ds) = 18 # base32_digits ds"
| "base32_digits (Digit_19 ds) = 19 # base32_digits ds"
| "base32_digits (Digit_20 ds) = 20 # base32_digits ds"
| "base32_digits (Digit_21 ds) = 21 # base32_digits ds"
| "base32_digits (Digit_22 ds) = 22 # base32_digits ds"
| "base32_digits (Digit_23 ds) = 23 # base32_digits ds"
| "base32_digits (Digit_24 ds) = 24 # base32_digits ds"
| "base32_digits (Digit_25 ds) = 25 # base32_digits ds"
| "base32_digits (Digit_26 ds) = 26 # base32_digits ds"
| "base32_digits (Digit_27 ds) = 27 # base32_digits ds"
| "base32_digits (Digit_28 ds) = 28 # base32_digits ds"
| "base32_digits (Digit_29 ds) = 29 # base32_digits ds"
| "base32_digits (Digit_30 ds) = 30 # base32_digits ds"
| "base32_digits (Digit_31 ds) = 31 # base32_digits ds"

definition fan_int32 :: "bool \<Rightarrow> fan_base32 \<Rightarrow> int" where
  "fan_int32 negative ds =
    (let x = foldl (\<lambda>acc digit. 32 * acc + digit) 0 (base32_digits ds)
     in int_of_integer (if negative then -x else x))"

lemma fan_int32_example: "fan_int32 True (Digit_1 (Digit_31 Digit_End)) = -63"
  by (simp add: fan_int32_def)

ML \<open>
structure Spong_Packed_Base32 =
struct

val digits = Vector.fromList
  [\<^Const>\<open>Digit_0\<close>, \<^Const>\<open>Digit_1\<close>, \<^Const>\<open>Digit_2\<close>, \<^Const>\<open>Digit_3\<close>,
   \<^Const>\<open>Digit_4\<close>, \<^Const>\<open>Digit_5\<close>, \<^Const>\<open>Digit_6\<close>, \<^Const>\<open>Digit_7\<close>,
   \<^Const>\<open>Digit_8\<close>, \<^Const>\<open>Digit_9\<close>, \<^Const>\<open>Digit_10\<close>, \<^Const>\<open>Digit_11\<close>,
   \<^Const>\<open>Digit_12\<close>, \<^Const>\<open>Digit_13\<close>, \<^Const>\<open>Digit_14\<close>, \<^Const>\<open>Digit_15\<close>,
   \<^Const>\<open>Digit_16\<close>, \<^Const>\<open>Digit_17\<close>, \<^Const>\<open>Digit_18\<close>, \<^Const>\<open>Digit_19\<close>,
   \<^Const>\<open>Digit_20\<close>, \<^Const>\<open>Digit_21\<close>, \<^Const>\<open>Digit_22\<close>, \<^Const>\<open>Digit_23\<close>,
   \<^Const>\<open>Digit_24\<close>, \<^Const>\<open>Digit_25\<close>, \<^Const>\<open>Digit_26\<close>, \<^Const>\<open>Digit_27\<close>,
   \<^Const>\<open>Digit_28\<close>, \<^Const>\<open>Digit_29\<close>, \<^Const>\<open>Digit_30\<close>, \<^Const>\<open>Digit_31\<close>];

fun pack n =
  let
    fun encode 0 acc = acc
      | encode k acc = encode (k div 32) (Vector.sub (digits, k mod 32) $ acc);
    val sign = if n < 0 then \<^Const>\<open>True\<close> else \<^Const>\<open>False\<close>;
  in \<^Const>\<open>fan_int32\<close> $ sign $ encode (Int.abs n) \<^Const>\<open>Digit_End\<close> end;

fun replace (t as f $ x) =
      if fastype_of t = \<^typ>\<open>int\<close> then
        let val (_, n) = HOLogic.dest_number t;
        in if Int.abs n < 32 then t else pack n end
      else replace f $ replace x
  | replace t = t;

end;
\<close>

end
