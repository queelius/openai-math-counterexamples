import Target

example : (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 6 * u / (432 - 6) + 48 / 432 ≤ 1 / 8) :=
  (Family118.cover_threshold 433 (by norm_num)).2 (by
    have hs : Real.sqrt 45657 ≤ 214 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
        (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    linarith)
