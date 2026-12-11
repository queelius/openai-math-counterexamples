import Target

open Family374

#print axioms solution

example (A R : ℝ) (hA : 0 ≤ A) (hR : 0 ≤ R) :
    A / 4 ≤ R ^ 2 * 0 / 8 + R / 2 * Real.sqrt (A * 0) ↔ A = 0 := by
  rw [absorption_iff A 0 R hA (by norm_num) hR, mul_zero]
  exact ⟨fun h => le_antisymm h hA, Eq.le⟩

example (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A / 4 ≤ 0 ^ 2 * B / 8 + 0 / 2 * Real.sqrt (A * B) ↔ A = 0 := by
  rw [absorption_iff A B 0 hA hB (by norm_num)]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul]
  exact ⟨fun h => le_antisymm h hA, Eq.le⟩

/-- The stronger-looking constant 4.9 fails already when B = R = 1. -/
example :
    ∃ A : ℝ, 0 ≤ A ∧ A / 4 ≤ 1 / 8 + Real.sqrt A / 2 ∧ 49 / 10 < A := by
  let c : ℝ := 5 / 2 + Real.sqrt 6
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_, ?_⟩
  · have hp := (absorption_iff c 1 1 hc (by norm_num) (by norm_num)).2
      (by dsimp [c]; norm_num : c ≤ (5 / 2 + Real.sqrt 6) * (1 : ℝ) ^ 2 * 1)
    norm_num at hp
    linarith
  · have h : (12 / 5 : ℝ) < Real.sqrt 6 :=
      (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
        (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    dsimp [c]
    linarith
