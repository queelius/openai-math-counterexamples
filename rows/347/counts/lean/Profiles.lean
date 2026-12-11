import Mathlib

set_option autoImplicit false

namespace Family347

open scoped BigOperators

/-- Finite convolution with zero extension and indices starting at zero. -/
def convolve (length : ℕ) (kernel profile : List ℕ) : List ℕ :=
  List.ofFn (n := length) fun j =>
    ∑ k ∈ Finset.range kernel.length,
      if k ≤ j.val then kernel[k]?.getD 0 * profile[j.val - k]?.getD 0 else 0

def Xtwo : List ℕ := List.replicate 6 2

def Xthree : List ℕ := convolve 6 [1, 1, 1, 1] [1, 2, 1]

def Ctwo : List ℕ := convolve 7 [1, 1] Xtwo
def Cthree : List ℕ := convolve 7 [1, 1] Xthree
def Mtwo : List ℕ := convolve 8 [1, 6, 1] Xtwo
def Mthree : List ℕ := convolve 8 [1, 6, 1] Xthree

def Cgenerators : List ℕ := List.zipWith max Ctwo Cthree
def Mgenerators : List ℕ := List.zipWith max Mtwo Mthree

/-- These are the per-parity coefficient rows in the integral count table. -/
theorem rows :
    Xthree = [1, 3, 4, 4, 3, 1] ∧
    Ctwo = [2, 4, 4, 4, 4, 4, 2] ∧
    Cthree = [1, 4, 7, 8, 7, 4, 1] ∧
    Cgenerators = [2, 4, 7, 8, 7, 4, 2] ∧
    Mtwo = [2, 14, 16, 16, 16, 16, 14, 2] ∧
    Mthree = [1, 9, 23, 31, 31, 23, 9, 1] ∧
    Mgenerators = [2, 14, 23, 31, 31, 23, 14, 2] := by decide

def numberOfGenerators (m : ℕ) (p q : List ℕ) : ℕ :=
  (List.zipWith (fun a b => max (m * a) (m * b)) p q).sum

theorem scale_generators (m : ℕ) (p q : List ℕ) :
    numberOfGenerators m p q = m * (List.zipWith max p q).sum := by
  unfold numberOfGenerators
  induction p generalizing q with
  | nil => simp
  | cons a as ih =>
    cases q with
    | nil => simp
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, ih, Nat.mul_add]
      rw [Nat.mul_max_mul_left]

/-- The arithmetic of the two parities after applying the input Künneth rule. -/
theorem counts (m : ℕ) :
    let b := 10 + m * (6 * 8 + 4 * 32)
    let tC := 2 * numberOfGenerators m Ctwo Cthree
    let tM := 2 * numberOfGenerators m Mtwo Mthree
    let lambdaC := 2 * b + 2 * tC
    let lambdaM := 8 * b + 2 * tM
    tC = 68 * m ∧ tM = 280 * m ∧
    lambdaC = 20 + 488 * m ∧ lambdaM = 80 + 1968 * m ∧
    lambdaM = 4 * lambdaC + 16 * m ∧
    8 * b + 4 * max (m * Mtwo.sum) (m * Mthree.sum) = 80 + 1920 * m := by
  dsimp
  rw [scale_generators, scale_generators]
  have hC : (List.zipWith max Ctwo Cthree).sum = 34 := by decide
  have hM : (List.zipWith max Mtwo Mthree).sum = 140 := by decide
  have h2 : Mtwo.sum = 96 := by decide
  have h3 : Mthree.sum = 128 := by decide
  rw [hC, hM, h2, h3, max_eq_right (by omega)]
  omega

noncomputable def deficit (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / (5 + 123 * ((n : ℝ) + 1))

theorem deficit_bounds (n : ℕ) : 1 / 128 ≤ deficit n ∧ deficit n < 1 / 123 := by
  have hn : (0 : ℝ) ≤ n := by positivity
  unfold deficit
  have h : 0 < 5 + 123 * ((n : ℝ) + 1) := by positivity
  constructor
  · apply (le_div_iff₀ h).2
    linarith
  · apply (div_lt_iff₀ h).2
    linarith

/-- The best uniform deficit is attained by the first member of the family. -/
theorem deficit_least : IsLeast (Set.range deficit) (1 / 128) := by
  constructor
  · exact ⟨0, by norm_num [deficit]⟩
  · rintro _ ⟨n, rfl⟩
    exact (deficit_bounds n).1

/-- The exact supremum of the ratios, over the natural-number family. -/
theorem deficit_lub : IsLUB (Set.range deficit) (1 / 123) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact (deficit_bounds n).2.le
  · intro b hb
    by_contra! h
    have hg : 0 < 1 - 123 * b := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (5 * b / (1 - 123 * b))
    have hprod := (div_lt_iff₀ hg).1 hn
    have hviol : b < deficit n := by
      unfold deficit
      apply (lt_div_iff₀ (by positivity)).2
      nlinarith
    exact (not_lt_of_ge (hb (Set.mem_range_self n))) hviol

end Family347
