import Absorption

set_option autoImplicit false

theorem solution :
    (∀ A B R : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ R →
      (A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) ↔
        A ≤ (5 / 2 + Real.sqrt 6) * R ^ 2 * B)) ∧
    IsLeast {C : ℝ | ∀ A B R : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ R →
      A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) →
        A ≤ C * R ^ 2 * B} (5 / 2 + Real.sqrt 6) ∧
    (2 + 2 * 8 * (5 / 2 + Real.sqrt 6) * 2 : ℝ) = 82 + 32 * Real.sqrt 6 ∧
    82 + 32 * Real.sqrt 6 < 162 :=
  ⟨Family374.absorption_iff, Family374.absorption_least, Family374.coefficient_chain⟩
