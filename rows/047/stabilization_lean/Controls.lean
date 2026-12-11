import Stabilization

namespace Family047Port

-- The consumer-facing types include rings with zero divisors and the zero ring.
example : Stabilization (ZMod 4) := stabilization _
example : Stabilization (ZMod 1) := stabilization _

universe u

example (R : Type u) [CommRing R] :
    Nonempty (Polynomial (MvPolynomial Variable R ⧸ Ideal.span {definingPolynomial R})
      ≃ₐ[R] MvPolynomial (Fin 5) R) :=
  stabilization R

-- Here p = 1, s = u = M = 0, E = 2 gives L = w = 2.
example :
    ((fromLinear (1 : ℤ) 0 0 2 0).shift (-2)).H = 0 := by
  norm_num [Point.H, Point.x, Point.shift, Point.cubeStep, fromLinear]

example :
    ((fromLinear (1 : ℤ) 0 0 2 0).shift 2).H = -4 := by
  norm_num [Point.H, Point.x, Point.shift, Point.cubeStep, fromLinear]

end Family047Port
