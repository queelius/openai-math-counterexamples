import Bidegrees
import Gluing

set_option autoImplicit false

namespace Family050

/-- Exact printed matrices and the full alternating bidegree calculation. -/
theorem exact_gluing_and_bidegrees {F : Type*} [Field F] [CharZero F]
    (i u v : F) (hi : i ^ 2 = -1) (hu : u ^ 2 = 2) (hv : v ^ 2 = 3) :
    let A := printedA i v
    let B := printedB i u v
    let C := A⁻¹ * B
    (eigenSix Complex.I (Real.sqrt 3 : ℂ) = Complex.exp (Complex.I * (Real.pi / 3 : ℝ))) ∧
    A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧
    A.trace = 1 ∧ B.trace = 1 ∧ C.trace = -u ∧ (A * B).trace = 1 + u ∧
    orderOf A = 6 ∧ orderOf B = 6 ∧ orderOf C = 8 ∧
    (∀ b : ℕ, (A ^ b = 1 ∧ B ^ b = 1 ∧ C ^ b = 1) ↔ 24 ∣ b) ∧
    (∀ (m : ℤ) (p : ℕ),
      let factors := alternatingFactors m p (twistDegree p)
      let total : ℤ := 21 * m * p * (2 * p + 1) + (2 * p + 1) * (2 * p - 1)
      factors = printedFactors m p ∧ factors.length = 2 * p + 1 ∧
      factors.sum = (total, total) ∧
      (1 ≤ m → 0 < p →
        ((∀ d ∈ factors, nonnegative d) ↔ 3 * m ≤ 2 * (p : ℤ) - 1))) := by
  obtain ⟨dA, dB, dC, tA, tB, tC, tAB, oA, oB, oC, h⟩ := printed_matrix_data i u v hi hu hv
  refine ⟨radical_matches_printed_exponential, dA, dB, dC, tA, tB, tC, tAB, oA, oB, oC, h, ?_⟩
  intro m p
  have he := alternating_eq_printed m p
  refine ⟨he, alternating_length m p _, ?_, ?_⟩
  · rw [he]
    exact printed_sum m p
  · intro hm hp
    rw [he]
    exact exact_bidegree_range m p hm hp

end Family050
