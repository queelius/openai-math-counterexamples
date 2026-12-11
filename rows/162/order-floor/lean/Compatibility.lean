import Mathlib

set_option autoImplicit false

namespace Family162

/-- Count unordered pairs of generator directions for the compatible slots. -/
theorem direction_floor (q : ℕ)
    (slots : Fin (2 * (q + 1)) → Finset (Fin (q + 1)))
    (hFour : ∀ i, (slots i).card = 4)
    (hShared : ∀ i j, i ≠ j → (slots i ∩ slots j).card ≤ 1) :
    24 ≤ q := by
  let pairs := fun i => (slots i).powersetCard 2
  have hdis :
      (↑(Finset.univ : Finset (Fin (2 * (q + 1)))) : Set _).PairwiseDisjoint pairs := by
    intro i _ j _ hij
    apply Finset.disjoint_left.2
    intro p hi hj
    obtain ⟨hsubi, hc⟩ := Finset.mem_powersetCard.1 hi
    obtain ⟨hsubj, _⟩ := Finset.mem_powersetCard.1 hj
    have hsub : p ⊆ slots i ∩ slots j := Finset.subset_inter hsubi hsubj
    have hn := (Finset.card_le_card hsub).trans (hShared i j hij)
    omega
  have hsub : Finset.univ.biUnion pairs ⊆ (Finset.univ : Finset (Fin (q + 1))).powersetCard 2 := by
    intro p hp
    obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.1 hp
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_powersetCard.1 hp).2⟩
  have hpairs (i : Fin (2 * (q + 1))) : (pairs i).card = 6 := by
    simp [pairs, Finset.card_powersetCard, hFour, Nat.choose]
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis] at h
  simp only [hpairs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.card_powersetCard, Nat.choose_two_right, Nat.add_sub_cancel] at h
  have hmul : 24 * (q + 1) ≤ q * (q + 1) := by
    have ht : 12 * (q + 1) ≤ q * (q + 1) / 2 := by
      calc
        12 * (q + 1) = 2 * (q + 1) * 6 := by ring
        _ ≤ (q + 1) * q / 2 := h
        _ = q * (q + 1) / 2 := by rw [mul_comm q]
    calc
      24 * (q + 1) = 2 * (12 * (q + 1)) := by ring
      _ ≤ q * (q + 1) := by omega
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

end Family162
