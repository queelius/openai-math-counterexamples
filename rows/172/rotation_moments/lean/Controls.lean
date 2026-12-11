import RotationObstruction

open scoped BigOperators TensorProduct
open Family172

namespace Family172Controls

-- These coordinates distinguish the two directions at a nonzero sine.
example : point (fun _ : Unit => (1 : ℚ)) (fun _ => 0) (3 / 5) (4 / 5) 1 () 2 = 4 / 5 := by
  change (0 + (4 / 5 : ℚ) * 1 + (3 / 5) * 0) = 4 / 5
  norm_num

example : point (fun _ : Unit => (1 : ℚ)) (fun _ => 0) (3 / 5) (4 / 5) 2 () 2 = -(4 / 5) := by
  change (0 + -(4 / 5 : ℚ) * 1 + (3 / 5) * 0) = -(4 / 5)
  norm_num

-- An independent statement of the triangular output under the differential-field assumptions.
example {K : Type*} [Field K] [CharZero K] (δ : Derivation ℚ K K) (s u v : K)
    (root : s ^ 2 = 3) (circle : u ^ 2 + v ^ 2 = 1) (du : δ u = -v) (dv : δ v = u)
    (B : Matrix (Fin 3) (Fin 3) (K ⊗[ℚ] K))
    (h : ∀ r j, tensorEvaluation (point triangleX (triangleY s) u v) B r j = 0) :
    LinearMap.mul' ℚ K (B 1 1) ≠ 1 ∨ LinearMap.mul' ℚ K (B 2 2) ≠ 1 := by
  by_contra! hd
  exact triangular_obstruction δ root circle du dv ⟨B, h, hd.1, hd.2⟩

/-- The constant-coordinate moment for one point when the central weight is changed to -1. -/
def wrongWeightMoment : ℚ :=
  ∑ r : Fin 3,
    (if r = 0 then -1 else 1) *
      ∑ j : Unit, (point (fun _ => 0) (fun _ => 0) 1 0 r j 0 : ℚ) ^ 2

theorem wrongWeightMoment_eq_one : wrongWeightMoment = 1 := by
  have hpoint (r : Fin 3) (j : Unit) :
      point (fun _ => 0) (fun _ => 0) (1 : ℚ) 0 r j 0 = 1 := by
    fin_cases r <;> change (1 + 0 * (0 : ℚ) + 0 * 0) = 1 <;> norm_num
  norm_num [wrongWeightMoment, Fin.sum_univ_three, hpoint, show (2 : Fin 3) ≠ 0 by decide]

#print axioms Family172.rotation_moments
#print axioms Family172.weighted_tensor_evaluations
#print axioms Family172.tensor_obstruction
#print axioms Family172.triangular_obstruction

end Family172Controls
