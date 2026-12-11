import Port

#print axioms Family050.exact_gluing_and_bidegrees

namespace Family050

example : ((secondFactor 2 3 0).2 = -1) := by decide

example : ¬ ∀ d ∈ printedFactors 2 3, nonnegative d := by
  rw [exact_bidegree_range 2 3 (by decide) (by decide)]
  decide

example : ∀ d ∈ printedFactors 2 4, nonnegative d := by
  rw [exact_bidegree_range 2 4 (by decide) (by decide)]
  decide

example {F : Type*} [Field F] [CharZero F] (i u v : F)
    (hi : i ^ 2 = -1) (hu : u ^ 2 = 2) (hv : v ^ 2 = 3) :
    let A := printedA i v
    let B := printedB i u v
    let C := A⁻¹ * B
    (A ^ 24 = 1 ∧ B ^ 24 = 1 ∧ C ^ 24 = 1) ∧
    ¬ (A ^ 12 = 1 ∧ B ^ 12 = 1 ∧ C ^ 12 = 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := printed_matrix_data i u v hi hu hv
  exact ⟨(h 24).mpr (by decide), fun h12 => (by decide : ¬ (24 : ℕ) ∣ 12) ((h 12).mp h12)⟩

end Family050
