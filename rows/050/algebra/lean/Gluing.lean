import Mathlib

set_option autoImplicit false

namespace Family050

open Matrix

variable {F : Type*} [Field F] [CharZero F]

def eigenSix (i v : F) : F := (1 + i * v) / 2

def printedA (i v : F) : Matrix (Fin 2) (Fin 2) F :=
  let a := eigenSix i v
  !![a, 0; 0, a⁻¹]

def printedS (i u v : F) : F := 1 / 2 - i * (1 + 2 * u) / (2 * v)

def printedB (i u v : F) : Matrix (Fin 2) (Fin 2) F :=
  let s := printedS i u v
  !![s, 1; u / 3, 1 - s]

omit [CharZero F] in
private theorem square_by_trace (X : Matrix (Fin 2) (Fin 2) F) :
    X ^ 2 = X.trace • X - X.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
    ring

private theorem neg_identity_ne_identity : -(1 : Matrix (Fin 2) (Fin 2) F) ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
  norm_num at h00

private theorem matrix_order_six (X : Matrix (Fin 2) (Fin 2) F)
    (h3 : X ^ 3 = -1) (h2 : X ^ 2 ≠ 1) : orderOf X = 6 := by
  have h6 : X ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h3]
    simp
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h6 ?_
  intro p hp hd
  have h : p ∣ 2 * 3 := hd
  rcases hp.dvd_mul.mp h with ht | ht
  · obtain rfl := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp ht
    simpa only [show (6 : ℕ) / 2 = 3 by decide, h3] using (neg_identity_ne_identity (F := F))
  · obtain rfl := (Nat.prime_three.dvd_iff_eq hp.ne_one).mp ht
    simpa only [show (6 : ℕ) / 3 = 2 by decide] using h2

private theorem matrix_order_eight (X : Matrix (Fin 2) (Fin 2) F) (h4 : X ^ 4 = -1) :
    orderOf X = 8 := by
  have h8 : X ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, h4]
    simp
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h8 ?_
  intro p hp hd
  have h : p ∣ 2 ^ 3 := hd
  obtain rfl := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)
  simpa only [show (8 : ℕ) / 2 = 4 by decide, h4] using (neg_identity_ne_identity (F := F))

omit [CharZero F] in
private theorem cube_of_trace_det_one (X : Matrix (Fin 2) (Fin 2) F)
    (ht : X.trace = 1) (hd : X.det = 1) : X ^ 3 = -1 := by
  have h2 : X ^ 2 = X - 1 := by simpa [ht, hd] using square_by_trace X
  rw [pow_succ, h2, sub_mul, one_mul, ← pow_two, h2]
  abel

omit [CharZero F] in
private theorem fourth_of_trace_det (X : Matrix (Fin 2) (Fin 2) F) (u : F)
    (hu : u ^ 2 = 2) (ht : X.trace = -u) (hd : X.det = 1) : X ^ 4 = -1 := by
  have h2 : X ^ 2 = (-u) • X - 1 := by
    simpa [ht, hd] using square_by_trace X
  have hsquare : (X ^ 2) * (X ^ 2) =
      (u ^ 2) • (X ^ 2) + (2 : F) • (u • X) + 1 := by
    conv_lhs => rw [h2]
    rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← pow_two]
    simp only [mul_one, one_mul, ← pow_two, neg_smul, two_smul, neg_pow_two, one_pow]
    abel
  calc
    X ^ 4 = X ^ 2 * X ^ 2 := by rw [← pow_add]
    _ = (u ^ 2) • X ^ 2 + (2 : F) • (u • X) + 1 := hsquare
    _ = -1 := by rw [hu, h2, neg_smul, smul_sub, smul_neg]; simp only [two_smul]; abel

/-- The least common exponent for the three explicit relative linear lifts. -/
theorem printed_matrix_data (i u v : F) (hi : i ^ 2 = -1) (hu : u ^ 2 = 2) (hv : v ^ 2 = 3) :
    let A := printedA i v
    let B := printedB i u v
    let C := A⁻¹ * B
    A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧
    A.trace = 1 ∧ B.trace = 1 ∧ C.trace = -u ∧ (A * B).trace = 1 + u ∧
    orderOf A = 6 ∧ orderOf B = 6 ∧ orderOf C = 8 ∧
    ∀ b : ℕ, (A ^ b = 1 ∧ B ^ b = 1 ∧ C ^ b = 1) ↔ 24 ∣ b := by
  let a := eigenSix i v
  let s := printedS i u v
  let A := printedA i v
  let B := printedB i u v
  let C := A⁻¹ * B
  have ha : a ^ 2 - a + 1 = 0 := by
    dsimp [a, eigenSix]
    linear_combination (v ^ 2 / 4) * hi - hv / 4
  have hainv : a⁻¹ = 1 - a := by
    apply inv_eq_of_mul_eq_one_left
    linear_combination -ha
  have hv0 : v ≠ 0 := by
    intro hz
    norm_num [hz] at hv
  have hs : s = (1 / 2 - i * (1 + 2 * u) * v / 6) := by
    dsimp [s, printedS]
    field_simp [hv0]
    linear_combination 2 * i * (1 + 2 * u) * hv
  have hdetA : A.det = 1 := by
    simp [A, printedA, Matrix.det_fin_two_of, show eigenSix i v = a by rfl, hainv]
    linear_combination -ha
  have htraceA : A.trace = 1 := by
    simp [A, printedA, Matrix.trace_fin_two_of, show eigenSix i v = a by rfl, hainv]
  have hdetB : B.det = 1 := by
    change (!![s, 1; u / 3, 1 - s] : Matrix (Fin 2) (Fin 2) F).det = 1
    rw [Matrix.det_fin_two_of, hs]
    linear_combination
      -(v ^ 2 * (1 + 2 * u) ^ 2 / 36) * hi +
      ((1 + 2 * u) ^ 2 / 36) * hv + hu / 3
  have htraceB : B.trace = 1 := by
    change (!![s, 1; u / 3, 1 - s] : Matrix (Fin 2) (Fin 2) F).trace = 1
    rw [Matrix.trace_fin_two_of]
    ring
  have hC : C = (!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) * B := by
    have hInv : A⁻¹ = (!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) := by
      rw [Matrix.inv_def, hdetA]
      simp [A, printedA, Matrix.adjugate_fin_two_of, show eigenSix i v = a by rfl, hainv]
    simp only [C, hInv]
  have hdetC : C.det = 1 := by
    rw [hC, Matrix.det_mul, hdetB, mul_one, Matrix.det_fin_two_of]
    linear_combination -ha
  have htraceC : C.trace = -u := by
    rw [hC, Matrix.trace_fin_two]
    change ((!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) *
        !![s, 1; u / 3, 1 - s]) 0 0 +
      ((!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) *
        !![s, 1; u / 3, 1 - s]) 1 1 = -u
    simp [Matrix.mul_apply, Fin.sum_univ_two, hs, a, eigenSix]
    linear_combination (v ^ 2 * (1 + 2 * u) / 6) * hi - (1 + 2 * u) / 6 * hv
  have htraceAB : (A * B).trace = 1 + u := by
    have hSum : A + (!![1 - a, 0; 0, a] : Matrix (Fin 2) (Fin 2) F) = 1 := by
      ext k l
      fin_cases k <;> fin_cases l <;>
        simp [A, printedA, show eigenSix i v = a by rfl, hainv]
    have h : A * B + C = B := by rw [hC, ← add_mul, hSum, one_mul]
    have ht := congrArg Matrix.trace h
    rw [Matrix.trace_add, htraceC, htraceB] at ht
    linear_combination ht
  have hA2 : A ^ 2 ≠ 1 := by
    intro h
    have he := square_by_trace A
    rw [h, htraceA, hdetA, one_smul, one_smul] at he
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) he
    simp [A, printedA, show eigenSix i v = a by rfl] at h00
    have ha2 : a = 2 := by linear_combination -h00
    rw [ha2] at ha
    norm_num at ha
  have hB2 : B ^ 2 ≠ 1 := by
    intro h
    have he := square_by_trace B
    rw [h, htraceB, hdetB, one_smul, one_smul] at he
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) he
    simp [B, printedB] at h01
  have oA := matrix_order_six A (cube_of_trace_det_one A htraceA hdetA) hA2
  have oB := matrix_order_six B (cube_of_trace_det_one B htraceB hdetB) hB2
  have oC := matrix_order_eight C (fourth_of_trace_det C u hu htraceC hdetC)
  refine ⟨hdetA, hdetB, hdetC, htraceA, htraceB, htraceC, htraceAB, oA, oB, oC, ?_⟩
  intro b
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one,
    ← orderOf_dvd_iff_pow_eq_one, oA, oB, oC]
  constructor
  · rintro ⟨h6, _, h8⟩
    exact Nat.lcm_dvd h6 h8
  · intro h24
    exact ⟨dvd_trans (by decide : 6 ∣ 24) h24, dvd_trans (by decide : 6 ∣ 24) h24,
      dvd_trans (by decide : 8 ∣ 24) h24⟩

/-- The radical used in the exact calculation is the paper's stated exponential. -/
theorem radical_matches_printed_exponential :
    eigenSix Complex.I (Real.sqrt 3 : ℂ) = Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  simp [eigenSix]
  ring

end Family050
