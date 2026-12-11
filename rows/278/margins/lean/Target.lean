import StripSeries

open scoped BigOperators

theorem solution :
    let a : ℕ → ℝ := fun n => 20 * (1 + (n : ℝ)) ^ 2 * 100 ^ n / ((2 * n).factorial : ℝ)
    let s := ∑' n, a n
    Summable a ∧ 8480189 < s ∧ s < 8480190 ∧
      2 * (s + 1) + 2 * (3 * s + 3) + 6 * (s + 1) ^ 2 < 432000000000000 := by
  obtain ⟨hs, hlo, hhi⟩ := Family278.sum_bracket
  have hn : 0 ≤ ∑' n, Family278.term n := by linarith only [hlo]
  exact ⟨hs, hlo, hhi, Family278.coefficient_bound _ hn hhi.le⟩
