import Encoding

open scoped BigOperators

theorem solution :
    (∀ (c : Fin 13 → ℕ), (∑ i, c i) = 5 → ∀ b : ℤ, 21 ≤ b →
      let digits : List ℤ :=
        [5 * ((c 0 : ℤ) + c 1 + c 2) - 5,
         5 * ((c 3 : ℤ) + c 4) - 5,
         5 * ((c 5 : ℤ) + c 6 + c 7) - 5,
         5 * ((c 8 : ℤ) + c 9) - 5,
         5 * ((c 10 : ℤ) + c 11 + c 12) - 5,
         (c 0 : ℤ) + c 1 - c 10,
         (c 3 : ℤ) - c 10 - c 11,
         (c 5 : ℤ) + c 6 - c 10 - c 11,
         (c 8 : ℤ) - c 10 - c 11,
         (c 1 : ℤ) - c 6]
      digits.foldr (fun d v => d + b * v) 0 = 0 ↔
        c = ![1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0] ∨
        c = ![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0] ∨
        c = ![0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0] ∨
        c = ![0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1]) ∧
    (∀ x : ℝ, 6 < x →
      ((∀ u : ℝ, 0 ≤ u → u ≤ 1 → 6 * u / (x - 6) + 48 / x ≤ 1 / 8) ↔
        219 + Real.sqrt 45657 ≤ x)) ∧
    (∀ K : ℝ, 0 ≤ K → max (72 * K) (120 * K / (1 / 8)) = 960 * K) :=
  ⟨Family118.four_patterns, Family118.cover_threshold, Family118.source_parameters⟩
