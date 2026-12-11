/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/
import Mathlib

namespace Family199

variable {K : Type*} [Field K]

/-- Coordinates in Ce with the ordered basis e, x, y, z, t, j. -/
abbrev CeCoords (K : Type*) := Fin 6 → K

/-- Coordinates in Cf with the ordered basis f, u, v, n. -/
abbrev CfCoords (K : Type*) := Fin 4 → K

/-- The augmentation takes the f coefficient. -/
def augmentation (a : CfCoords K) : K := a 0

/-- Right multiplication by u, in the displayed bases. -/
def rightU (q : K) (a : CeCoords K) : CfCoords K :=
  ![0, a 0, a 1 + a 2, (1 + q) * a 4]

/-- Right multiplication by the source element x + q^i y. -/
def rightEll (q : K) (i : ℕ) (a : CeCoords K) : CeCoords K :=
  ![0, a 0, q ^ i * a 0, q ^ (i + 1) * a 1 + a 2, 0, (1 + q ^ (i + 2)) * a 4]

theorem divided_preimage (c y : K) (hy : c = 0 → y = 0) : c * (y / c) = y := by
  by_cases hc : c = 0
  · simp [hc, hy hc]
  · rw [mul_comm, div_mul_cancel₀ _ hc]

theorem range_rightU (q : K) (v : CfCoords K) :
    v ∈ Set.range (rightU q) ↔ v 0 = 0 ∧ (1 + q = 0 → v 3 = 0) := by
  constructor
  · rintro ⟨a, rfl⟩
    simp [rightU]
    intro h
    simp [h]
  · rintro ⟨h0, hn⟩
    refine ⟨![v 1, v 2, 0, 0, v 3 / (1 + q), 0], ?_⟩
    funext i
    fin_cases i <;> simp [rightU, h0, divided_preimage _ _ hn]

theorem range_rightEll (q : K) (i : ℕ) (v : CeCoords K) :
    v ∈ Set.range (rightEll q i) ↔
      v 0 = 0 ∧ v 2 = q ^ i * v 1 ∧ v 4 = 0 ∧ (1 + q ^ (i + 2) = 0 → v 5 = 0) := by
  constructor
  · rintro ⟨a, rfl⟩
    simp [rightEll]
    intro h
    simp [h]
  · rintro ⟨h0, hy, ht, hj⟩
    refine ⟨![v 1, 0, v 3, 0, v 5 / (1 + q ^ (i + 2)), 0], ?_⟩
    funext l
    fin_cases l <;> simp [rightEll, h0, hy, ht, divided_preimage _ _ hj]

variable [CharP K 2]

theorem one_add_zero_iff (x : K) : 1 + x = 0 ↔ x = 1 := by
  rw [CharTwo.add_eq_zero, eq_comm]

theorem rightU_zero (q : K) (v : CeCoords K) :
    rightU q v = 0 ↔ v 0 = 0 ∧ v 2 = v 1 ∧ (1 + q) * v 4 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [rightU] using congrFun h 1,
      (CharTwo.add_eq_zero.mp (by simpa [rightU] using congrFun h 2)).symm,
      by simpa [rightU] using congrFun h 3⟩
  · rintro ⟨h0, hy, ht⟩
    funext j
    fin_cases j <;> simp [rightU, h0, hy, ht, CharTwo.add_self_eq_zero]

theorem rightEll_zero (q : K) (i : ℕ) (v : CeCoords K) :
    rightEll q i v = 0 ↔
      v 0 = 0 ∧ v 2 = q ^ (i + 1) * v 1 ∧ (1 + q ^ (i + 2)) * v 4 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [rightEll] using congrFun h 1,
      (CharTwo.add_eq_zero.mp (by simpa [rightEll] using congrFun h 3)).symm,
      by simpa [rightEll] using congrFun h 5⟩
  · rintro ⟨h0, hy, ht⟩
    funext j
    fin_cases j <;> simp [rightEll, h0, hy, ht, CharTwo.add_self_eq_zero]

omit [CharP K 2] in
theorem augmentation_surjective : Function.Surjective (augmentation (K := K)) :=
  fun a => ⟨![a, 0, 0, 0], rfl⟩

theorem rightU_comp (q : K) (v : CeCoords K) : rightU q (rightEll q 0 v) = 0 := by
  rw [rightU_zero]
  simp [rightEll]

theorem rightEll_succ_comp (q : K) (i : ℕ) (v : CeCoords K) :
    rightEll q i (rightEll q (i + 1) v) = 0 := by
  rw [rightEll_zero]
  simp [rightEll]

theorem exact_augmentation (q : K) :
    Function.Exact (rightU q) augmentation ↔ q ≠ 1 := by
  constructor
  · intro h hq
    let n : CfCoords K := ![0, 0, 0, 1]
    have hn : n ∈ Set.range (rightU q) := (h n).mp rfl
    have impossible := ((range_rightU q n).mp hn).2 ((one_add_zero_iff _).mpr hq)
    simp [n] at impossible
  · intro h v
    rw [range_rightU]
    simp [augmentation, one_add_zero_iff, h]

omit [CharP K 2] in
private theorem exact_pair {W : Type*} [Zero W] (q : K) (i : ℕ) (a b : K) (g : CeCoords K → W)
    (kernel : ∀ v, g v = 0 ↔ v 0 = 0 ∧ v 2 = q ^ i * v 1 ∧ a * v 4 = 0)
    (hb : b = 1 + q ^ (i + 2)) :
    Function.Exact (rightEll q i) g ↔ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro h
    constructor
    · intro ha
      let t : CeCoords K := ![0, 0, 0, 0, 1, 0]
      have ht : g t = 0 := (kernel t).mpr (by simp [t, ha])
      have impossible := ((range_rightEll q i t).mp ((h t).mp ht)).2.2.1
      simp [t] at impossible
    · intro hzero
      let j : CeCoords K := ![0, 0, 0, 0, 0, 1]
      have hj : g j = 0 := (kernel j).mpr (by simp [j])
      have impossible := ((range_rightEll q i j).mp ((h j).mp hj)).2.2.2 (hb ▸ hzero)
      simp [j] at impossible
  · rintro ⟨ha, hn⟩ v
    rw [kernel, range_rightEll, ← hb]
    simp [mul_eq_zero, ha, hn]

theorem exact_degree_one (q : K) :
    Function.Exact (rightEll q 0) (rightU q) ↔ q ≠ 1 ∧ q ^ 2 ≠ 1 := by
  simpa only [one_add_zero_iff, ne_eq] using
    exact_pair q 0 (1 + q) (1 + q ^ 2) (rightU q)
      (fun v => by simpa using rightU_zero q v) rfl

theorem exact_higher (q : K) (i : ℕ) :
    Function.Exact (rightEll q (i + 1)) (rightEll q i) ↔
      q ^ (i + 2) ≠ 1 ∧ q ^ (i + 3) ≠ 1 := by
  simpa only [one_add_zero_iff, ne_eq] using
    exact_pair q (i + 1) (1 + q ^ (i + 2)) (1 + q ^ (i + 3)) (rightEll q i)
      (rightEll_zero q i) rfl

/-- Exactness at degree 0 uses the augmentation, and degree i+2 uses rightEll i. -/
def exactAt (q : K) : ℕ → Prop
  | 0 => Function.Exact (rightU q) augmentation
  | 1 => Function.Exact (rightEll q 0) (rightU q)
  | i + 2 => Function.Exact (rightEll q (i + 1)) (rightEll q i)

theorem exactAt_positive (q : K) (n : ℕ) (hn : 0 < n) :
    exactAt q n ↔ q ^ n ≠ 1 ∧ q ^ (n + 1) ≠ 1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simpa [exactAt] using exact_degree_one q
    | succ i => exact exact_higher q i

/-- The seed cascade is exact at every degree exactly when no positive power is 1. -/
theorem exact_all_iff (q : K) : (∀ n, exactAt q n) ↔ orderOf q = 0 := by
  rw [orderOf_eq_zero_iff']
  constructor
  · intro h n hn
    exact ((exactAt_positive q n hn).mp (h n)).1
  · intro h n
    by_cases hn : n = 0
    · subst n
      exact (exact_augmentation q).mpr (by simpa using h 1 Nat.one_pos)
    · have hp : 0 < n := Nat.pos_of_ne_zero hn
      exact (exactAt_positive q n hp).mpr ⟨h n hp, h (n + 1) (by omega)⟩

/-- At any finite order greater than one, the first defect is in degree order minus one. -/
theorem first_failure (q : K) (hn : 1 < orderOf q) :
    ¬ exactAt q (orderOf q - 1) ∧ ∀ n < orderOf q - 1, exactAt q n := by
  constructor
  · have hp : 0 < orderOf q - 1 := by omega
    intro h
    have hne := ((exactAt_positive q _ hp).mp h).2
    rw [show orderOf q - 1 + 1 = orderOf q by omega] at hne
    exact hne (pow_orderOf_eq_one q)
  · intro n hlt
    by_cases hz : n = 0
    · subst n
      apply (exact_augmentation q).mpr
      intro he
      have := orderOf_eq_one_iff.mpr he
      omega
    · apply (exactAt_positive q n (Nat.pos_of_ne_zero hz)).mpr
      constructor
      · intro he
        have := orderOf_le_of_pow_eq_one (Nat.pos_of_ne_zero hz) he
        omega
      · intro he
        have := orderOf_le_of_pow_eq_one (Nat.succ_pos n) he
        omega

theorem zero_exact (n : ℕ) : exactAt (0 : K) n := by
  have h : orderOf (0 : K) = 0 := by
    rw [orderOf_eq_zero_iff']
    intro m hm
    simp [zero_pow (Nat.ne_of_gt hm)]
  exact (exact_all_iff (0 : K)).mpr h n

/-- The vector in the last two basis coordinates. -/
def tailVector (p : K × K) : CeCoords K := ![0, 0, 0, 0, p.1, p.2]

/-- A cycle's t coordinate and its j coordinate when j is not a boundary. -/
noncomputable def tailResidual (b : K) (v : CeCoords K) : K × K := by
  classical
  exact (v 4, if b = 0 then v 5 else 0)

omit [CharP K 2] in
/-- Two tail coordinates give a unique representative modulo the coordinate image. -/
theorem tail_residual_unique (r b : K) (v : CeCoords K)
    (h0 : v 0 = 0) (hy : v 2 = r * v 1) :
    ∃! p : K × K, (b ≠ 0 → p.2 = 0) ∧
      (v - tailVector p) 0 = 0 ∧
      (v - tailVector p) 2 = r * (v - tailVector p) 1 ∧
      (v - tailVector p) 4 = 0 ∧ (b = 0 → (v - tailVector p) 5 = 0) := by
  classical
  refine ⟨tailResidual b v, ⟨?_, ?_⟩, ?_⟩
  · intro hb
    simp [tailResidual, hb]
  · exact ⟨by simp [tailVector, h0], by simp [tailVector, hy],
      by simp [tailVector, tailResidual], fun hz => by simp [tailVector, tailResidual, hz]⟩
  · rintro p ⟨hp, _, _, ht, hj⟩
    apply Prod.ext
    · change v 4 - p.1 = 0 at ht
      exact (sub_eq_zero.mp ht).symm
    · by_cases hb : b = 0
      · have h := hj hb
        change v 5 - p.2 = 0 at h
        simpa [tailResidual, hb] using (sub_eq_zero.mp h).symm
      · simpa [tailResidual, hb] using hp hb

/-- At degree i+2, the two residual coordinates represent t and j in a cycle. -/
theorem higher_residual (q : K) (i : ℕ) (v : CeCoords K) (hv : rightEll q i v = 0) :
    let b := 1 + q ^ (i + 3)
    ((q ^ (i + 2) ≠ 1 → (tailResidual b v).1 = 0) ∧
      rightEll q i (tailVector (tailResidual b v)) = 0) ∧
    ∃! p : K × K, (q ^ (i + 3) ≠ 1 → p.2 = 0) ∧
      v - tailVector p ∈ Set.range (rightEll q (i + 1)) := by
  obtain ⟨h0, hy, ht⟩ := (rightEll_zero q i v).mp hv
  constructor
  · constructor
    · intro h
      exact (mul_eq_zero.mp ht).resolve_left (fun hz => h ((one_add_zero_iff _).mp hz))
    · apply (rightEll_zero q i _).mpr
      exact ⟨by simp [tailVector], by simp [tailVector], by simpa [tailVector, tailResidual] using ht⟩
  · simpa only [ne_eq, range_rightEll, one_add_zero_iff] using
      tail_residual_unique (q ^ (i + 1)) (1 + q ^ (i + 3)) v h0 hy

end Family199
