import Mathlib

/- SPDX-License-Identifier: MIT
   Alexander Richard Towell, with OpenAI Codex assistance.
   The coefficient-ring statement from Counterexamples PR #18.
   This file spells out its target for comparison with the complex mission. -/

namespace Family047Port

inductive Variable
  | p | s | u | F | J
  deriving DecidableEq

variable (R : Type*) [CommRing R]

noncomputable def definingPolynomial : MvPolynomial Variable R :=
  let p := MvPolynomial.X .p
  let s := MvPolynomial.X .s
  let u := MvPolynomial.X .u
  let F := MvPolynomial.X .F
  let J := MvPolynomial.X .J
  let x := s ^ 2 + u ^ 3 + p ^ 2 * F
  x ^ 2 * F - (1 + 2 * s * x) * J - p ^ 2 * J ^ 2 - p * u

abbrev SourceRing := MvPolynomial Variable R ⧸ Ideal.span {definingPolynomial R}

def Stabilization : Prop :=
  Nonempty (Polynomial (SourceRing R) ≃ₐ[R] MvPolynomial (Fin 5) R)

example :
    MvPolynomial.eval (R := ℤ) (fun
      | .p => 2
      | .s | .u | .F | .J => 1) (definingPolynomial ℤ) = 17 := by
  norm_num [definingPolynomial]

end Family047Port
