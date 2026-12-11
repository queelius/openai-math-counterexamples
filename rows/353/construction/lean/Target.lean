import Stationary

theorem solution :
    let stationary := fun (m A B D : ℝ) =>
      let k := m + 2
      let γ := (m + 3) / k
      A * (1 + B - A) = 0 ∧
        B * (m + A + γ * B * D - m * B) = 0 ∧
        (k - D) * A - (m - 1) * D + B * D * (1 + (1 - γ) * D) = 0
    (∀ m : ℝ, 1 ≤ m →
      ((∃ A B D : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧ stationary m A B D) ↔ 9 ≤ m)) ∧
    (∀ A B D : ℝ, 0 < A → 0 < B →
      (stationary 9 A B D ↔ A = 9 / 2 ∧ B = 7 / 2 ∧ D = 33 / 7)) := by
  exact ⟨Family353.positive_stationary_iff, Family353.dimension_nine_unique⟩
