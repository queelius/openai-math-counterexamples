import Target

/-- The scalar bound at 4.9 must be rejected. -/
example :
    IsLeast {C : ℝ | ∀ A B R : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ R →
      A / 4 ≤ R ^ 2 * B / 8 + R / 2 * Real.sqrt (A * B) →
        A ≤ C * R ^ 2 * B} (49 / 10) := solution.2.1
