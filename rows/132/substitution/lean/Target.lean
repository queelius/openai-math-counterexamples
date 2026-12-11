import Parameters

theorem solution :
    let h := fun M : ℕ => Nat.log2 (2 * M ^ 2) + 1
    let r := fun M : ℕ => Nat.sqrt (M - 1) + 1
    (∀ M : ℕ, (h M + 2) ^ 2 ≤ 4 * M ↔ 57 ≤ M) ∧
    (∀ M : ℕ, 81 ≤ M → (h M ≤ r M ↔ 290 ≤ M)) ∧
    (∀ M : ℕ, 0 < M → M ≤ r M ^ 2 ∧ ∀ z : ℕ, M ≤ z ^ 2 → r M ≤ z) ∧
    (∀ M : ℕ, 57 ≤ M → (max (r M) (h M)) ^ 2 ≤ 4 * M) := by
  exact ⟨Family132Parameters.exact_budget, Family132Parameters.labels_fit_iff,
    Family132Parameters.ceilingRoot_spec, Family132Parameters.widened_label_budget⟩
