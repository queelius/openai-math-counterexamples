import Mathlib

set_option autoImplicit false

namespace Family046

/-- A mask encodes coefficients on the ordered monomials ξ^a η^c, a,c < 4. -/
abbrev Coefficients := Nat
abbrev Columns := Nat → Coefficients

def monomial (a c : ℕ) : Coefficients :=
  if a < 4 && c < 4 then 1 <<< (4 * a + c) else 0

def support (x : Coefficients) : List ℕ :=
  (List.range 16).filter fun j => x.testBit j

def multiply (x y : Coefficients) : Coefficients :=
  (support x).foldl (fun r a =>
    (support y).foldl (fun r c =>
      r ^^^ monomial (a / 4 + c / 4) (a % 4 + c % 4)) r) 0

def power (x : Coefficients) : ℕ → Coefficients
  | 0 => monomial 0 0
  | n + 1 => multiply x (power x n)

def act (op : Columns) (x : Coefficients) : Coefficients :=
  (support x).foldl (fun r k => r ^^^ op k) 0

def shiftBasis (k : ℕ) : Coefficients := monomial (k / 4) (k % 4)
def xi : Coefficients := monomial 1 0
def eta : Coefficients := monomial 0 1
def unitMask : Coefficients := monomial 0 0
def invertXi : Coefficients := xi ^^^ monomial 2 0 ^^^ monomial 3 0
def invertEta : Coefficients := eta ^^^ monomial 0 2 ^^^ monomial 0 3

def shiftLinear (a c : ℕ) : Coefficients :=
  (a % 2 * xi) ^^^ (c % 2 * eta)

/-- The substitution of the involution in the truncated polynomial model. -/
def sigma (a c : ℕ) : Columns :=
  let prefactor := multiply (power (unitMask ^^^ xi) a) (power (unitMask ^^^ eta) c)
  fun k => multiply prefactor (multiply (power invertXi (k / 4)) (power invertEta (k % 4)))

def sigmaMinusIdentity (a c : ℕ) (k : ℕ) : Coefficients :=
  sigma a c k ^^^ shiftBasis k

def totalDegree (k : ℕ) : ℕ := k / 4 + k % 4

def degreePart (d : ℕ) (x : Coefficients) : Coefficients :=
  ((support x).filter fun k => totalDegree k == d).foldl
    (fun y k => y ^^^ shiftBasis k) 0

/-- The weight-one formula u + ξ²∂ξ + η²∂η, on each original monomial. -/
def dColumn (u : Coefficients) (k : ℕ) : Coefficients :=
  let a := k / 4
  let c := k % 4
  multiply u (shiftBasis k) ^^^
    (a % 2 * monomial (a + 1) c) ^^^ (c % 2 * monomial a (c + 1))

def allColumns (check : ℕ → Bool) : Bool := (List.range 16).all check

def checkInvolution (a c : ℕ) : Bool := allColumns fun k =>
    act (sigma a c) (sigma a c k) == shiftBasis k &&
    act (sigma a c) (multiply (unitMask ^^^ xi) (sigma a c k)) ==
      multiply (unitMask ^^^ invertXi) (shiftBasis k) &&
    act (sigma a c) (multiply (unitMask ^^^ eta) (sigma a c k)) ==
      multiply (unitMask ^^^ invertEta) (shiftBasis k)

def checkLeading (a c : ℕ) : Bool := allColumns fun k =>
    (support (sigmaMinusIdentity a c k)).all (fun l => totalDegree k < totalDegree l) &&
    degreePart (totalDegree k + 1) (sigmaMinusIdentity a c k) == dColumn (shiftLinear a c) k

def coordinateColumns (u v : Coefficients) : Columns :=
  fun k => multiply (power u (k / 4)) (power v (k % 4))

def alternateD (u v : Coefficients) (a c : ℕ) : Coefficients :=
    ((1 + a) % 2 * multiply (power u (a + 1)) (power v c)) ^^^
    (c % 2 * multiply (power u a) (power v (c + 1)))

/-- Invert the two by two matrix of the two distinct nonzero linear forms. -/
def inverseForms (u v : Coefficients) : Coefficients × Coefficients :=
    ((if v.testBit 1 then xi else 0) ^^^ (if u.testBit 1 then eta else 0),
     (if v.testBit 4 then xi else 0) ^^^ (if u.testBit 4 then eta else 0))

def checkCoordinates (u v : Coefficients) : Bool :=
  let forward := coordinateColumns u v
  let linInv := inverseForms u v
  let backward := coordinateColumns linInv.1 linInv.2
  allColumns fun k =>
    act forward (backward k) == shiftBasis k &&
    act backward (forward k) == shiftBasis k &&
    act (dColumn u) (forward k) == alternateD u v (k / 4) (k % 4) &&
    act (dColumn u) (dColumn u k) == 0

def nonzeroForms : List Coefficients := [xi, eta, xi ^^^ eta]

def checkBothCoordinates (u : Coefficients) : Bool :=
  nonzeroForms.all fun v => (v == u) || checkCoordinates u v

theorem all_admissible_shifts (a c : Fin 4) :
    shiftLinear a c ≠ 0 →
      checkInvolution a c = true ∧ checkLeading a c = true ∧
        checkBothCoordinates (shiftLinear a c) = true := by
  fin_cases a <;> fin_cases c <;> decide

/-- Each tuple holds the even and odd coefficient sets in the u-coordinate. -/
abbrev EvenCoefficients := Fin 2 → Fin 4 → ZMod 2
abbrev SplitCoefficients := EvenCoefficients × EvenCoefficients

def vDerivation (x : EvenCoefficients) : EvenCoefficients :=
  fun a b => if b = 2 then x a 1 else 0

def dSplit (x : SplitCoefficients) : SplitCoefficients :=
  (vDerivation x.1, x.1 + vDerivation x.2)

private theorem v_sq_zero (x : EvenCoefficients) : vDerivation (vDerivation x) = 0 := by
  funext a b
  by_cases hb : b = 2 <;> simp [vDerivation, hb]

private theorem v_add (x y : EvenCoefficients) :
    vDerivation (x + y) = vDerivation x + vDerivation y := by
  funext a b
  by_cases hb : b = 2 <;> simp [vDerivation, hb]

private theorem v_zero : vDerivation 0 = 0 := by
  funext a b
  by_cases hb : b = 2 <;> simp [vDerivation, hb]

private theorem even_add_self (x : EvenCoefficients) : x + x = 0 := by
  funext a b
  have hf : (2 : ZMod 2) = 0 := by decide
  change x a b + x a b = 0
  rw [← two_mul, hf, zero_mul]

/-- A concrete direct-sum isomorphism sends (c,c') to c + d(c'). -/
def evenPlusImage (x : EvenCoefficients × EvenCoefficients) : SplitCoefficients :=
  (x.1 + vDerivation x.2, x.2)

def recoverEvenAndImage (x : SplitCoefficients) : EvenCoefficients × EvenCoefficients :=
  (x.1 - vDerivation x.2, x.2)

theorem direct_sum_inverses :
    Function.LeftInverse recoverEvenAndImage evenPlusImage ∧
    Function.RightInverse recoverEvenAndImage evenPlusImage := by
  constructor <;> intro x <;>
    simp [evenPlusImage, recoverEvenAndImage]

theorem d_sq_zero (x : SplitCoefficients) : dSplit (dSplit x) = 0 := by
  simp [dSplit, v_add, v_sq_zero, even_add_self]

theorem kernel_eq_image (x : SplitCoefficients) :
    dSplit x = 0 ↔ ∃ y : SplitCoefficients, dSplit y = x := by
  constructor
  · intro hx
    have h : x.1 + vDerivation x.2 = 0 := by
      exact congrArg Prod.snd hx
    have hh : vDerivation x.2 = x.1 := by
      calc
        vDerivation x.2 = vDerivation x.2 + (x.1 + x.1) := by rw [even_add_self, add_zero]
        _ = (x.1 + vDerivation x.2) + x.1 := by abel
        _ = x.1 := by rw [h, zero_add]
    refine ⟨(x.2, 0), ?_⟩
    simp [dSplit, hh, v_zero]
  · rintro ⟨y, rfl⟩
    exact d_sq_zero y

theorem image_from_even (x : SplitCoefficients) :
    (∃ y : SplitCoefficients, dSplit y = x) ↔ ∃ c : EvenCoefficients, dSplit (c, 0) = x := by
  constructor
  · intro hx
    have hz := (kernel_eq_image x).2 hx
    obtain ⟨y, hy⟩ := (kernel_eq_image x).1 hz
    have hv0 : vDerivation y.2 + vDerivation y.2 = 0 := even_add_self _
    refine ⟨y.1 + vDerivation y.2, ?_⟩
    rw [← hy]
    simp [dSplit, v_add, v_sq_zero, v_zero]
  · rintro ⟨c, hc⟩
    exact ⟨(c, 0), hc⟩

end Family046
