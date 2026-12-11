/- SPDX-License-Identifier: Apache-2.0 -/
import Integral

open MvPolynomial Family049.AbhyankarSathaye

-- The point still works in characteristic two.
example : eval (criticalPoint (K := ZMod 2)) F = -1 := eval_F
example (i : Fin 4) : eval (criticalPoint (K := ZMod 2)) (pderiv i F) = 0 :=
  critical_derivatives i

-- The isomorphism does not need nontriviality, and non-coordinateness
-- also applies when the nonzero ring has zero divisors.
noncomputable example :
    (R (ZMod 1) ⧸ Ideal.span {F}) ≃ₐ[ZMod 1] MvPolynomial (Fin 3) (ZMod 1) :=
  fiberEquiv
example : ¬ ∃ (e : R (ZMod 4) ≃ₐ[ZMod 4] R (ZMod 4)) (i : Fin 4), e (X i) = F := by
  let _ : Fact (1 < 4) := ⟨by decide⟩
  exact F_not_coordinate

-- Renaming into five ambient variables produces a polynomial in four
-- variables on the quotient side.
noncomputable example :
    (MvPolynomial (Fin 5) ℤ ⧸ Ideal.span {extendedF (by decide : 4 ≤ 5)}) ≃ₐ[ℤ]
      MvPolynomial (Fin 4) ℤ :=
  extendedFiberEquiv (by decide)
