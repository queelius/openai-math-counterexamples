import Target

#print axioms solution

example : Family351.radialExponent 12 < 5 / 2 :=
  (Family351.exponent_window 12 (by decide)).2.2 (by decide)

example : ¬ Family351.radialExponent 11 < 5 / 2 := by
  simpa using (Family351.exponent_window 11 (by decide)).2

example : 0 < ((29 : ℝ) - 28) / 2 - 0 * Real.sqrt 29 := by norm_num
example : ¬ 0 < ((28 : ℝ) - 28) / 2 - 0 * Real.sqrt 28 := by norm_num
