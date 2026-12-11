import Compatibility
import Incidence

theorem solution :
    (∀ (q : ℕ) (slots : Fin (2 * (q + 1)) → Finset (Fin (q + 1))),
      (∀ i, (slots i).card = 4) →
      (∀ i j, i ≠ j → (slots i ∩ slots j).card ≤ 1) →
      24 ≤ q) ∧
    (∀ (q : ℕ), 4 ≤ q →
      ∀ (D : Fin (q + 1) × Fin 3 → Finset (Fin (q * q))),
        let R := Finset.univ \ Finset.univ.biUnion D
        (∀ i j, (D i ∩ D j).card =
          if i = j then q else if i.1 = j.1 then 0 else 1) →
        ∀ (C : Fin (q - 3) → Finset (Fin (q * q))),
          (Pairwise fun i j => Disjoint (C i) (C j)) →
          ∀ (g : Fin (q + 1)),
            (∀ p, (∃ i : Fin 3, p ∈ D (g, i)) ∨ p ∈ Finset.univ.biUnion C) →
            ∀ (ρ : ℝ),
              (∀ i, ρ * (q : ℝ) ≤ ((C i ∩ R).card : ℝ)) →
              (R ⊆ Finset.univ.biUnion C → (1 - ρ / 4) * (q : ℝ) ≤ ((q - 3 : ℕ) : ℝ)) →
              ρ ≤ 1 / 4 ∧ 48 ≤ q ∧ (Nat.Prime q → 53 ≤ q)) := by
  exact ⟨Family162.direction_floor, Family162.order_floor⟩
