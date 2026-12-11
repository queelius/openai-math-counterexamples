import Witness

open Family059

-- In the first control, the factors multiply back to each base and the exponents cancel.
example : check [(6, 1), (2, -1), (3, -1)] [[2, 3], [2], [3]] = true := by
  decide +kernel

example : check [(6, 1), (2, -1), (3, -1)] [[2, 3], [2], [5]] = false := by
  decide +kernel

theorem changedExponent : check [(6, 2), (2, -1), (3, -1)] [[2, 3], [2], [3]] = false := by
  decide +kernel

-- An exact type check in the consumer's notation, without the helper ratio definitions.
example :
    ∃ e : ℕ →₀ ℤ,
      (∀ b ∈ e.support, 0 < 2 * b ∧ 2 * b < 177147 ∧ b % 3 ≠ 0) ∧
      0 < e.sum (fun _ z => z) ∧
      e.prod (fun b z => ((177147 - (b : ℚ)) / b) ^ z) = 1 ∧
      e.prod (fun b z => (((354294 + (b : ℚ)) * (354294 - (b : ℚ))) /
        ((531441 - (b : ℚ)) * (177147 + (b : ℚ)))) ^ z) = 1 := by
  have h := seed_product
  dsimp only at h
  norm_num only [show (3 ^ 11 : ℕ) = 177147 by decide, Nat.cast_ofNat] at h
  norm_num at h ⊢
  exact h
