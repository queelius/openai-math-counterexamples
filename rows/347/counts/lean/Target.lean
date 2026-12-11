import Profiles

open scoped BigOperators

theorem solution :
    let convolve := fun (length : ℕ) (kernel profile : List ℕ) =>
      List.ofFn (n := length) fun j =>
        ∑ k ∈ Finset.range kernel.length,
          if k ≤ j.val then kernel[k]?.getD 0 * profile[j.val - k]?.getD 0 else 0
    let Xtwo := List.replicate 6 (2 : ℕ)
    let Xthree := convolve 6 [1, 1, 1, 1] [1, 2, 1]
    let Ctwo := convolve 7 [1, 1] Xtwo
    let Cthree := convolve 7 [1, 1] Xthree
    let Mtwo := convolve 8 [1, 6, 1] Xtwo
    let Mthree := convolve 8 [1, 6, 1] Xthree
    let generators := fun (m : ℕ) (p q : List ℕ) =>
      (List.zipWith (fun a b => max (m * a) (m * b)) p q).sum
    let deficit := fun n : ℕ => ((n : ℝ) + 1) / (5 + 123 * ((n : ℝ) + 1))
    (List.zipWith max Ctwo Cthree = [2, 4, 7, 8, 7, 4, 2] ∧
      List.zipWith max Mtwo Mthree = [2, 14, 23, 31, 31, 23, 14, 2]) ∧
    (∀ m : ℕ,
      let b := 10 + m * (6 * 8 + 4 * 32)
      let tC := 2 * generators m Ctwo Cthree
      let tM := 2 * generators m Mtwo Mthree
      let lambdaC := 2 * b + 2 * tC
      let lambdaM := 8 * b + 2 * tM
      tC = 68 * m ∧ tM = 280 * m ∧
      lambdaC = 20 + 488 * m ∧ lambdaM = 80 + 1968 * m ∧
      lambdaM = 4 * lambdaC + 16 * m ∧
      8 * b + 4 * max (m * Mtwo.sum) (m * Mthree.sum) = 80 + 1920 * m) ∧
    IsLeast (Set.range deficit) (1 / 128) ∧ IsLUB (Set.range deficit) (1 / 123) := by
  exact ⟨⟨Family347.rows.2.2.2.1, Family347.rows.2.2.2.2.2.2⟩,
    Family347.counts, Family347.deficit_least, Family347.deficit_lub⟩
