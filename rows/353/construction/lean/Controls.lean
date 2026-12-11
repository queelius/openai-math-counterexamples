import Target

#print axioms solution

example : Family353.Stationary 9 (9 / 2) (7 / 2) (33 / 7) :=
  (Family353.dimension_nine_unique _ _ _ (by norm_num) (by norm_num)).2 ⟨rfl, rfl, rfl⟩

example : ¬ (∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ 0 < d ∧ Family353.Stationary 8 a b d) := by
  rw [Family353.positive_stationary_iff 8 (by norm_num)]
  norm_num
