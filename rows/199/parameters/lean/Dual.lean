/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/
import Seed

namespace Family199

variable {K : Type*} [Field K]

/-- Coordinates in fC with basis f, t, j, n. -/
abbrev LeftFCoords (K : Type*) := Fin 4 → K

/-- Coordinates in eC with basis e, x, y, z, u, v. -/
abbrev LeftECoords (K : Type*) := Fin 6 → K

/-- The first dual differential, given by left multiplication by u. -/
def leftU (q : K) (a : LeftFCoords K) : LeftECoords K :=
  ![0, q * a 1, a 1, a 2, a 0, a 3]

/-- Left multiplication by x + q^i y in the dual complex. -/
def leftEll (q : K) (i : ℕ) (a : LeftECoords K) : LeftECoords K :=
  ![0, a 0, q ^ i * a 0, q ^ i * a 1 + q * a 2, 0, (1 + q ^ i) * a 4]

theorem leftU_injective (q : K) : Function.Injective (leftU q) := by
  intro a b h
  funext i
  fin_cases i
  · simpa [leftU] using congrFun h 4
  · simpa [leftU] using congrFun h 2
  · simpa [leftU] using congrFun h 3
  · simpa [leftU] using congrFun h 5

theorem range_leftU (q : K) (v : LeftECoords K) :
    v ∈ Set.range (leftU q) ↔ v 0 = 0 ∧ v 1 = q * v 2 := by
  constructor
  · rintro ⟨a, rfl⟩
    simp [leftU]
  · rintro ⟨h0, hx⟩
    refine ⟨![v 4, v 2, v 3, v 5], ?_⟩
    funext i
    fin_cases i <;> simp [leftU, h0, hx]

theorem leftEll_zero (q : K) (i : ℕ) (v : LeftECoords K) :
    leftEll q i v = 0 ↔
      v 0 = 0 ∧ q ^ i * v 1 + q * v 2 = 0 ∧ (1 + q ^ i) * v 4 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [leftEll] using congrFun h 1,
      by simpa [leftEll] using congrFun h 3,
      by simpa [leftEll] using congrFun h 5⟩
  · rintro ⟨h0, hz, hu⟩
    funext j
    fin_cases j <;> simp [leftEll, h0, hz, hu]

theorem range_leftEll (q : K) (i : ℕ) (v : LeftECoords K) :
    v ∈ Set.range (leftEll q i) ↔
      v 0 = 0 ∧ v 2 = q ^ i * v 1 ∧ v 4 = 0 ∧
      (q = 0 → q ^ i = 0 → v 3 = 0) ∧ (1 + q ^ i = 0 → v 5 = 0) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro hq hi
      change q ^ i * a 1 + q * a 2 = 0
      rw [hi, hq]
      simp
    · intro h
      have hh : (leftEll q i a) 5 = (1 + q ^ i) * a 4 := rfl
      rw [hh, h, zero_mul]
  · rintro ⟨h0, hy, hu, hz, hv⟩
    by_cases hq : q = 0
    · refine ⟨![v 1, v 3 / q ^ i, 0, 0, v 5 / (1 + q ^ i), 0], ?_⟩
      funext j
      fin_cases j <;>
        simp [leftEll, h0, hy, hu, divided_preimage _ _ (hz hq), divided_preimage _ _ hv]
    · refine ⟨![v 1, 0, v 3 / q, 0, v 5 / (1 + q ^ i), 0], ?_⟩
      funext j
      fin_cases j <;>
        simp [leftEll, h0, hy, hu, divided_preimage _ _ (fun h => (hq h).elim),
          divided_preimage _ _ hv]

variable [CharP K 2]

theorem dual_exact_one (q : K) : Function.Exact (leftU q) (leftEll q 0) := by
  intro v
  rw [leftEll_zero, range_leftU]
  simp [CharTwo.add_eq_zero, CharTwo.add_self_eq_zero]

/-- The coordinate coboundaries compose to zero at every parameter. -/
theorem leftEll_succ_comp (q : K) (i : ℕ) (v : LeftECoords K) :
    leftEll q (i + 1) (leftEll q i v) = 0 := by
  apply (leftEll_zero q (i + 1) _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · change q ^ (i + 1) * v 0 + q * (q ^ i * v 0) = 0
    rw [pow_succ', mul_assoc, CharTwo.add_self_eq_zero]
  · simp [leftEll]

/-- For nonzero q, the residual u and v coordinates measure all higher dual defects. -/
theorem higher_dual_residual (q : K) (hq : q ≠ 0) (i : ℕ) (v : LeftECoords K)
    (hv : leftEll q (i + 1) v = 0) :
    let b := 1 + q ^ i
    ((q ^ (i + 1) ≠ 1 → (tailResidual b v).1 = 0) ∧
      leftEll q (i + 1) (tailVector (tailResidual b v)) = 0) ∧
    ∃! p : K × K, (q ^ i ≠ 1 → p.2 = 0) ∧
      v - tailVector p ∈ Set.range (leftEll q i) := by
  obtain ⟨h0, hy, hU⟩ := (leftEll_zero q (i + 1) v).mp hv
  have hxy : v 2 = q ^ i * v 1 := by
    apply mul_left_cancel₀ hq
    rw [← mul_assoc, ← pow_succ']
    exact (CharTwo.add_eq_zero.mp hy).symm
  constructor
  · constructor
    · intro h
      exact (mul_eq_zero.mp hU).resolve_left (fun hz => h ((one_add_zero_iff _).mp hz))
    · apply (leftEll_zero q (i + 1) _).mpr
      exact ⟨by simp [tailVector], by simp [tailVector],
        by simpa [tailVector, tailResidual] using hU⟩
  · simpa only [range_leftEll, hq, false_implies, true_and, ne_eq, one_add_zero_iff] using
      tail_residual_unique (q ^ i) (1 + q ^ i) v h0 hxy

end Family199
