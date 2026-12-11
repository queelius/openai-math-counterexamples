import Target

open Family195

#print axioms solution

example : HasUnitMinor 5 (.inl 0) (.inr 0) :=
  node_has_unit_minor 5 (.inl 0) (.inr 0) (by decide)

example : ¬ HasUnitMinor 5 (.inl 0) (.inl 0) := by decide
example : ¬ (0 < (6 : ℚ)^3 * ((6 : ℚ)^2 - 40)) := by norm_num
example : 0 < (7 : ℚ)^3 * ((7 : ℚ)^2 - 40) :=
  (obstruction_threshold 7 (by decide)).2 le_rfl
