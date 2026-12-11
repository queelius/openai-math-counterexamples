import Port

open Family046

#print axioms Family046.exact_margin_and_frattini

example : checkRelatorBasis 1 3 = true := relator_basis_checks 1 3 (by decide)
example : checkLeading 0 3 = true := (all_admissible_shifts 0 3 (by decide)).2.1
example : checkCoordinates xi xi = false := by decide
example : monodromyMajorant (49 / 200) 579 < 1 / 100 := (exact_majorant_cutoff 579).2 (by decide)
example : ¬ monodromyMajorant (49 / 200) 578 < 1 / 100 :=
  fun h => (by decide : ¬ 579 ≤ 578) ((exact_majorant_cutoff 578).1 h)
