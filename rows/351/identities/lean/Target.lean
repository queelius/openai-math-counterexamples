import Thresholds

theorem solution :
    let d := fun q : ℕ =>
      ((q : ℝ) + 1 - Real.sqrt (((q : ℝ) + 1) * ((q : ℝ) - 7))) / 2
    (∀ q : ℕ, 0 ≤ ((q : ℝ) + 1) * ((q : ℝ) - 7) ↔ 7 ≤ q) ∧
    (∀ q : ℕ, 7 ≤ q → 2 < d q ∧ (d q < 5 / 2 ↔ 12 ≤ q)) ∧
    (∀ (q : ℕ) (C : ℝ), 0 ≤ C →
      (0 < ((q : ℝ) - 28) / 2 - C * Real.sqrt q ↔
        C + Real.sqrt (C ^ 2 + 28) < Real.sqrt q) ∧
      (0 < ((q : ℝ) - 28) / 2 - C * Real.sqrt q → 29 ≤ q)) ∧
    (∀ q : ℕ, 1 ≤ q →
      ((∀ ρ y : ℝ, -4 ≤ ρ → ρ ≤ 0 → -2 ≤ y → y ≤ 2 →
        let R := Real.sqrt (1 - 2 * ((q : ℝ) - 1) * ρ / q) + y / Real.sqrt q
        1 / 2 ≤ R ∧ R ≤ 7 / 2) ↔ 16 ≤ q)) := by
  exact ⟨Family351.radicand_nonneg, Family351.exponent_window, Family351.margin_window, Family351.cylinder_window⟩
