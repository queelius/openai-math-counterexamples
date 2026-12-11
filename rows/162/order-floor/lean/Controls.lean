import Target

open Family162

#print axioms solution

-- The arithmetic inequalities are feasible at 48, before requiring primality.
example : 48 ≤ (48 : ℕ) := (arithmetic_floor 48 (1 / 4) (by norm_num) (by norm_num)).1

example : ∀ ρ : ℝ, ρ ≤ 1 / 4 → ¬ (1 - ρ / 4) * (47 : ℝ) ≤ 47 - 3 := by
  intro ρ hρ hConc
  have h := (arithmetic_floor 47 ρ hρ (by exact_mod_cast hConc)).1
  omega

-- The integer-order and prime-order floors are different.
example : Nat.Prime 53 := by decide
example : ¬ Nat.Prime 49 := by decide

-- Two coinciding four-element sets violate the pairwise condition.
example : ¬ ((Finset.univ : Finset (Fin 4)) ∩ Finset.univ).card ≤ 1 := by decide
