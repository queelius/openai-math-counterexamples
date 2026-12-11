import Target

open Family118

#print axioms solution

example : (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 6 * u / (433 - 6) + 48 / 433 ≤ 1 / 8) := by
  apply (cover_threshold 433 (by norm_num)).2
  have hs : Real.sqrt 45657 ≤ 214 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

example : ¬ (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 6 * u / (432 - 6) + 48 / 432 ≤ 1 / 8) := by
  intro h
  have h1 := h 1 (by norm_num) (by norm_num)
  norm_num at h1

example : (digitTotals ![0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0]).foldr
    (fun d v => d + 100 * v) 0 ≠ 0 := by decide

example : (digitTotals ![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0]).foldr
    (fun d v => d + 100 * v) 0 = 0 := by decide
