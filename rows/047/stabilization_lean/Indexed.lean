import Stabilization

/- SPDX-License-Identifier: MIT
   Alexander Richard Towell, with OpenAI Codex assistance. -/

namespace Family047Port

noncomputable section

open MvPolynomial

private def coordinateIndices : Variable ≃ Fin 5 where
  toFun
    | .p => 0
    | .s => 1
    | .u => 2
    | .F => 3
    | .J => 4
  invFun i := ![Variable.p, Variable.s, Variable.u, Variable.F, Variable.J] i
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

variable (R : Type*) [CommRing R]

def indexedPolynomial : MvPolynomial (Fin 5) R :=
  let v : Fin 5 → MvPolynomial (Fin 5) R := X
  let x := v 1 ^ 2 + v 2 ^ 3 + v 0 ^ 2 * v 3
  x ^ 2 * v 3 - (1 + 2 * v 1 * x) * v 4 - v 0 ^ 2 * v 4 ^ 2 - v 0 * v 2

private theorem rename_definingPolynomial :
    renameEquiv R coordinateIndices (definingPolynomial R) = indexedPolynomial R := by
  simp [definingPolynomial, indexedPolynomial, renameEquiv_apply, coordinateIndices, map_ofNat]

private def indexedSourceEquiv :
    SourceRing R ≃ₐ[R] MvPolynomial (Fin 5) R ⧸ Ideal.span {indexedPolynomial R} := by
  refine Ideal.quotientEquivAlg _ _ (renameEquiv R coordinateIndices) ?_
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun h => Ideal.span {h}) (rename_definingPolynomial R).symm

theorem stabilization_indexed :
    Nonempty (Polynomial (MvPolynomial (Fin 5) R ⧸ Ideal.span {indexedPolynomial R})
      ≃ₐ[R] MvPolynomial (Fin 5) R) :=
  ⟨(Polynomial.mapAlgEquiv (indexedSourceEquiv R).symm).trans (cylinderEquiv R)⟩

#print axioms stabilization_indexed

end
end Family047Port
