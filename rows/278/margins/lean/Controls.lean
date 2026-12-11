import Target

open Family278
open scoped BigOperators

#print axioms solution

example : term 21 ≤ term 20 / 4 := tail_step 20 le_rfl

example : ¬ ((∑' n, term n) ≤ 8480189) :=
  not_le.mpr sum_bracket.2.1

example : 2 * ((8480190 : ℝ) + 1) + 2 * (3 * 8480190 + 3) +
    6 * (8480190 + 1) ^ 2 < 432000000000000 := by norm_num
