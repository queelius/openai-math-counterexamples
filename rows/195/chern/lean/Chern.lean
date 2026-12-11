import Mathlib

set_option autoImplicit false

namespace Family195

/-- The ramification and Euler-characteristic formulas give these differences. -/
theorem chern_differences (n : ℚ) (hn : 0 < n) :
    let d := n ^ 5
    let k2 := 5 * d * (1 - 2 / n) ^ 2
    let c2 := d * (2 - 10 / n + 15 / n ^ 2)
    let h2 := 5 * d / n ^ 2
    k2 - 2 * c2 = n ^ 3 * (n ^ 2 - 10) ∧
    k2 - 2 * c2 - 6 * h2 = n ^ 3 * (n ^ 2 - 40) ∧
    3 * c2 - k2 = n ^ 3 * (n - 5) ^ 2 := by
  dsimp
  have hn0 : n ≠ 0 := ne_of_gt hn
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

theorem obstruction_threshold (n : ℕ) (hn : 0 < n) :
    0 < (n : ℚ) ^ 3 * ((n : ℚ) ^ 2 - 40) ↔ 7 ≤ n := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  rw [mul_pos_iff_of_pos_left (pow_pos hnq _)]
  constructor
  · intro h
    by_contra! h'
    have h6 : (n : ℚ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
    have hsq := (sq_le_sq₀ hnq.le (by norm_num : (0 : ℚ) ≤ 6)).2 h6
    linarith
  · intro h
    have h7 : (7 : ℚ) ≤ n := by exact_mod_cast h
    have hsq := (sq_le_sq₀ (by norm_num : (0 : ℚ) ≤ 7) hnq.le).2 h7
    linarith

end Family195
