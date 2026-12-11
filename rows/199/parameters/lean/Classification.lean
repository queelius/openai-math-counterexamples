/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/
import DualZero

namespace Family199

/-- Parameter strata in the source coordinates, with the zero-parameter dual dimensions. -/
theorem parameter_classification {K : Type*} [Field K] [CharP K 2] (q : K) :
    let u (a : Fin 6 → K) : Fin 4 → K := ![0, a 0, a 1 + a 2, (1 + q) * a 4]
    let aug (a : Fin 4 → K) : K := a 0
    let ell (i : ℕ) (a : Fin 6 → K) : Fin 6 → K :=
      ![0, a 0, q ^ i * a 0, q ^ (i + 1) * a 1 + a 2, 0, (1 + q ^ (i + 2)) * a 4]
    let exactDegree : ℕ → Prop := fun
      | 0 => Function.Exact u aug
      | 1 => Function.Exact (ell 0) u
      | i + 2 => Function.Exact (ell (i + 1)) (ell i)
    (exactDegree 0 ↔ q ≠ 1) ∧
    (∀ n : ℕ, 0 < n → (exactDegree n ↔ q ^ n ≠ 1 ∧ q ^ (n + 1) ≠ 1)) ∧
    ((∀ n, exactDegree n) ↔ orderOf q = 0) ∧
    (1 < orderOf q → ¬ exactDegree (orderOf q - 1) ∧ ∀ n < orderOf q - 1, exactDegree n) ∧
    ∀ i : ℕ, ∃ out : (Fin 6 → K) →ₗ[K] (Fin 6 → K),
      (∀ a, out a = ![0, a 0, 0, 0, 0, a 4]) ∧
      ∃ incoming : (Fin 6 → K) →ₗ[K] LinearMap.ker out,
        (∀ a, (incoming a : Fin 6 → K) =
          if i = 0 then ![0, a 0, a 0, a 1, 0, 0] else ![0, a 0, 0, 0, 0, a 4]) ∧
        Module.finrank K (LinearMap.ker out ⧸ LinearMap.range incoming) = 2 := by
  refine ⟨exact_augmentation q, exactAt_positive q, exact_all_iff q, first_failure q, ?_⟩
  intro i
  refine ⟨leftEllLinear 0 (i + 1), ?_, zeroDualIncoming i, ?_, zero_dual_dimension i⟩
  · intro a
    change leftEll (0 : K) (i + 1) a = _
    simp [leftEll, pow_succ]
  · intro a
    change leftEll (0 : K) i a = _
    cases i <;> simp [leftEll, pow_succ, CharTwo.add_self_eq_zero]

end Family199
