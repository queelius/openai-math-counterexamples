/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/
import Dual

namespace Family199

variable {K : Type*} [Field K] [CharP K 2]

/-- The coordinate dual differential as a linear map. -/
def leftEllLinear (q : K) (i : ℕ) : LeftECoords K →ₗ[K] LeftECoords K where
  toFun := leftEll q i
  map_add' v w := by
    funext j
    fin_cases j <;> simp [leftEll, Pi.add_apply, mul_add, add_assoc, add_comm, add_left_comm]
  map_smul' c v := by
    funext j
    fin_cases j <;> simp [leftEll, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm]

/-- Cycles in dual degree i+2 at the zero parameter. -/
abbrev zeroDualCycles (K : Type*) [Field K] (i : ℕ) :=
  LinearMap.ker (leftEllLinear (0 : K) (i + 1))

/-- The image of the preceding differential, with codomain restricted to cycles. -/
def zeroDualIncoming (i : ℕ) : LeftECoords K →ₗ[K] zeroDualCycles K i :=
  (leftEllLinear (0 : K) i).codRestrict _
    (fun v => LinearMap.mem_ker.mpr (leftEll_succ_comp 0 i v))

/-- Residual coordinates x minus y and v in degree two, y and z thereafter. -/
def zeroDualProjection (i : ℕ) : LeftECoords K →ₗ[K] K × K where
  toFun v := match i with
    | 0 => (v 1 - v 2, v 5)
    | _ + 1 => (v 2, v 3)
  map_add' v w := by
    (cases i <;> ext <;> simp [Pi.add_apply]); ring
  map_smul' c v := by
    cases i <;> ext <;> simp [Pi.smul_apply, smul_eq_mul, mul_sub]

/-- Restrict the residual projection to cycles. -/
def zeroDualResidual (i : ℕ) : zeroDualCycles K i →ₗ[K] K × K :=
  (zeroDualProjection i).comp (LinearMap.ker (leftEllLinear (0 : K) (i + 1))).subtype

omit [CharP K 2] in
private theorem zeroDualCycle_coordinates (i : ℕ) (v : zeroDualCycles K i) :
    (v : LeftECoords K) 0 = 0 ∧ (v : LeftECoords K) 4 = 0 := by
  have hv : leftEll (0 : K) (i + 1) (v : LeftECoords K) = 0 := LinearMap.mem_ker.mp v.property
  obtain ⟨h0, _, ht⟩ := (leftEll_zero _ _ _).mp hv
  exact ⟨h0, by simpa [pow_succ] using ht⟩

private theorem mem_zeroDualIncoming (i : ℕ) (v : zeroDualCycles K i) :
    v ∈ LinearMap.range (zeroDualIncoming i) ↔ (v : LeftECoords K) ∈ Set.range (leftEll 0 i) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

theorem zeroDualResidual_ker (i : ℕ) :
    LinearMap.ker (zeroDualResidual (K := K) i) = LinearMap.range (zeroDualIncoming i) := by
  ext v
  obtain ⟨h0, hu⟩ := zeroDualCycle_coordinates i v
  rw [LinearMap.mem_ker, mem_zeroDualIncoming, range_leftEll]
  cases i with
  | zero =>
    change (((v : LeftECoords K) 1 - (v : LeftECoords K) 2), (v : LeftECoords K) 5) = 0 ↔ _
    rw [Prod.mk_eq_zero, sub_eq_zero]
    simp [h0, hu, CharTwo.add_self_eq_zero, eq_comm]
  | succ i =>
    change ((v : LeftECoords K) 2, (v : LeftECoords K) 3) = 0 ↔ _
    simp [h0, hu, pow_succ]

omit [CharP K 2] in
theorem zeroDualResidual_surjective (i : ℕ) :
    Function.Surjective (zeroDualResidual (K := K) i) := by
  rintro ⟨x, y⟩
  cases i with
  | zero =>
    let v : LeftECoords K := ![0, x, 0, 0, 0, y]
    have hv : v ∈ LinearMap.ker (leftEllLinear (0 : K) (0 + 1)) := by
      apply LinearMap.mem_ker.mpr
      change leftEll (0 : K) (0 + 1) v = 0
      rw [leftEll_zero]
      simp [v]
    refine ⟨⟨v, hv⟩, ?_⟩
    change (v 1 - v 2, v 5) = (x, y)
    simp [v]
  | succ i =>
    let v : LeftECoords K := ![0, 0, x, y, 0, 0]
    have hv : v ∈ LinearMap.ker (leftEllLinear (0 : K) (i + 1 + 1)) := by
      apply LinearMap.mem_ker.mpr
      change leftEll (0 : K) (i + 1 + 1) v = 0
      rw [leftEll_zero]
      simp [v, pow_succ]
    exact ⟨⟨v, hv⟩, rfl⟩

/-- At q=0, each dual cohomology space from degree two is linearly equivalent to K². -/
noncomputable def zeroDualCohomology (i : ℕ) :
    (zeroDualCycles K i ⧸ LinearMap.range (zeroDualIncoming (K := K) i)) ≃ₗ[K] K × K := by
  rw [← zeroDualResidual_ker (K := K) i]
  exact (zeroDualResidual (K := K) i).quotKerEquivOfSurjective (zeroDualResidual_surjective i)

theorem zero_dual_dimension (i : ℕ) :
    Module.finrank K (zeroDualCycles K i ⧸ LinearMap.range (zeroDualIncoming (K := K) i)) = 2 := by
  rw [(zeroDualCohomology (K := K) i).finrank_eq, Module.finrank_prod, Module.finrank_self]

end Family199
