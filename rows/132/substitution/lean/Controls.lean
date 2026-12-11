import Target

open Family132Parameters

#print axioms solution

example : (height 57 + 2)^2 ≤ 4 * 57 := (exact_budget 57).2 (by decide)
example : ¬ ((height 56 + 2)^2 ≤ 4 * 56) := by rw [exact_budget]; decide
example : height 290 ≤ ceilingRoot 290 := (labels_fit_iff 290 (by decide)).2 (by decide)
example : ¬ height 289 ≤ ceilingRoot 289 := by rw [labels_fit_iff 289 (by decide)]; decide
