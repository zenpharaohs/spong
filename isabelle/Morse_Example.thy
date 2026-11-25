theory Morse_Example
  imports Morse "HOL-Library.Code_Target_Numeral"
begin

section \<open>The minimal-quartet inventory\<close>

text \<open>
  The dyadic input coefficients and exact loss coefficients are those of the
  \<^verbatim>\<open>minimal-quartet\<close> zoo case with uniform moments.
  The intervals are witnesses only: the checker verifies their signs,
  root counts and completeness on the entire real line. The concrete checks
  use Isabelle’s code-evaluation oracle.
\<close>

definition quartet_f :: "real list" where
  "quartet_f = [1705005647104795 / 35184372088832,
    -2258999958357337 / 8796093022208, 8676587948027905 / 35184372088832]"

definition quartet_g :: "real list" where
  "quartet_g = [5879245861113339 / 18014398509481984,
    -8950506505333295 / 4503599627370496, 5458984298647427 / 4503599627370496]"

definition quartet_A :: "real list" where
  "quartet_A = [(34565531895418327014292603728921 / 324518553658426726783156020576256), (-52622228326348790511049965322005 / 81129638414606681695789005144064), (192317844247732855222032118842803 / 121694457621910022543683507716096), (-48860674477556110236830329181965 / 40564819207303340847894502572032), (29800509572879140458621653720329 / 101412048018258352119736256430080)]"

definition quartet_B :: "real list" where
  "quartet_B = [(116411585934222993853361708071 / 158456325028528675187087900672), (-1036454269809721354973264521435 / 1901475900342344102245054808064), (731277571167287849953632717029 / 475368975085586025561263702016)]"

definition quartet_C :: real where
  "quartet_C = (217638766705135992400149833109 / 618970019642690137449562112)"

definition uniform_moment_sum :: "real list \<Rightarrow> nat \<Rightarrow> real" where
  "uniform_moment_sum p k = sum_list (map (\<lambda>i. p ! i / real (1 + i + k)) [0..<length p])"

lemma quartet_coefficients:
  "quartet_A = map (\<lambda>i. pmul quartet_g quartet_g ! i / real (1 + i)) [0..<5] \<and>
   quartet_B = map (\<lambda>i. quartet_g ! i * uniform_moment_sum quartet_f i) [0..<3] \<and>
   quartet_C = uniform_moment_sum (pmul quartet_f quartet_f) 0"
  by eval

definition quartet_cells :: "morse_cell list" where
  "quartet_cells = [Gap (-63/100), Root (-62/100) False,
    Gap (31/100), Root (32/100) True,
    Gap (63/100), Root (64/100) False,
    Gap (184/100), Root (185/100) True, Gap 4]"

lemma quartet_check: "inventory_ok 12 quartet_A quartet_B (-4) quartet_cells"
  by eval

lemma quartet_intervals:
  "root_intervals (-4) quartet_cells =
    [(-63/100, -62/100, False), (31/100, 32/100, True),
     (63/100, 64/100, False), (184/100, 185/100, True)]"
  by (simp add: quartet_cells_def)

lemmas quartet_inventory =
  model.critical_inventory[OF quartet_check, unfolded quartet_intervals]

lemmas quartet_hessian_types =
  model.inventory_hessian_type[OF quartet_check, unfolded quartet_intervals]

lemmas quartet_morse = model.inventory_morse[OF quartet_check]

lemmas quartet_unique_critical =
  model.inventory_unique_critical[OF quartet_check, unfolded quartet_intervals]

lemma quartet_missing_root_refused:
  "\<not> inventory_ok 12 quartet_A quartet_B (-4)
    [Gap (31/100), Root (32/100) True, Gap (63/100), Root (64/100) False,
     Gap (184/100), Root (185/100) True, Gap 4]"
  by eval

lemma quartet_wrong_type_refused:
  "\<not> inventory_ok 12 quartet_A quartet_B (-4)
    (Gap (-63/100) # Root (-62/100) True # drop 2 quartet_cells)"
  by eval

end
