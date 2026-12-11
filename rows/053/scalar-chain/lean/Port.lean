/- SPDX-License-Identifier: MIT -/
import Residues

namespace Family053

open scoped BigOperators

/-- Exact binomial formulas for the finite residues, the infinity cutoff and
the negative normalized scalar after the source's change of variable. -/
theorem family053_explicit_residue_sign (chi : ℕ) (hc : 1 ≤ chi) :
    let t := 25*chi-1
    let n := 27*chi-5
    let m := 24*chi
    let r₀ (d : ℕ) : ℕ :=
      ∑ j ∈ Finset.range (t+1),
        if 2*j ≤ d then t.choose j * ((d-2*j)+(m-1)).choose (d-2*j) else 0
    let r₁ : ℤ :=
      ∑ j ∈ Finset.range (t+1), (t.choose j:ℤ) *
        (if 2*j ≤ n then (-1:ℤ)^(m-1) * (((n-2*j)+(m-1)).choose (m-1):ℤ)
          else ((2*j-(n+1)).choose (m-1):ℤ))
    let atInfinity : ℤ := if chi ≤ 3 then -(r₀ (3-chi):ℤ) else 0
    let denominator := (2:ℚ)^chi * 6^t * (t.factorial:ℚ)
    r₀ n =
      (∑ j ∈ Finset.range (n/2+1), t.choose j * ((n-2*j)+(m-1)).choose (n-2*j)) ∧
    (51*chi-6).choose n ≤ r₀ n ∧
    0 < r₀ n ∧
    (atInfinity = 0 ↔ 4 ≤ chi) ∧
    ((r₀ n:ℤ) + r₁ + atInfinity = 0) ∧
    (r₁:ℚ) / denominator < 0 ∧
    (4 ≤ chi → r₁ = -(r₀ n:ℤ) ∧ (r₁:ℚ) / denominator = -(r₀ n:ℚ) / denominator) := by
  refine ⟨explicitZero _ _ _ (by omega), zero_lower_for_chi hc, zero_positive_for_chi hc,
    residueInfinity_cutoff hc, sum_residues chi hc, scalar_negative chi hc, ?_⟩
  intro h
  exact ⟨(sign_at_one h).1, (sign_at_one h).2.1⟩

#print axioms family053_explicit_residue_sign

end Family053
