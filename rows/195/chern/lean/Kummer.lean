import Mathlib

set_option autoImplicit false

namespace Family195

/-- The six lines of the complete quadrangle, indexed by their endpoints. -/
def edges : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def incident (e : Fin 6) (v : Fin 4) : Bool :=
  (edges e).1 == v || (edges e).2 == v

abbrev Branch := Fin 6 ⊕ Fin 4

/-- Distinct lines meet after the blowup precisely when they have no common endpoint.
The exceptional branch at a point meets the three lines through that point. -/
def meets : Branch → Branch → Bool
  | .inl e, .inl f => !(incident e (edges f).1 || incident e (edges f).2)
  | .inl e, .inr v => incident e v
  | .inr v, .inl e => incident e v
  | .inr _, .inr _ => false

def order : Branch → Fin 6 → ℤ
  | .inl e, f => if e = f then 1 else 0
  | .inr v, f => if incident f v then 1 else 0

/-- Each non-omitted coordinate is the valuation of the corresponding line ratio.
The omitted coordinate is an extra zero. -/
def valuation (omitted : Fin 6) (branch : Branch) (coordinate : Fin 6) : ℤ :=
  order branch coordinate - order branch omitted

def determinant (d : Fin 6) (p q : Branch) (i j : Fin 6) : ℤ :=
  valuation d p i * valuation d q j - valuation d p j * valuation d q i

abbrev HasUnitMinor (d : Fin 6) (p q : Branch) : Prop :=
  ∃ i j : Fin 6, i ≠ d ∧ j ≠ d ∧
    (determinant d p q i j = 1 ∨ determinant d p q i j = -1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem node_has_unit_minor : ∀ (d : Fin 6) (p q : Branch),
    meets p q = true → HasUnitMinor d p q := by decide +kernel

/-- The unit minor proves independence after reducing modulo any modulus, or
over any other commutative coefficient ring. -/
theorem node_independence (d : Fin 6) (p q : Branch) (hm : meets p q = true)
    (R : Type*) [CommRing R] (a b : R)
    (h : ∀ i : Fin 6, a * (valuation d p i : R) + b * (valuation d q i : R) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨i, j, _, _, hdet⟩ := node_has_unit_minor d p q hm
  let x := (valuation d p i : R)
  let y := (valuation d q i : R)
  let z := (valuation d p j : R)
  let w := (valuation d q j : R)
  have hi : a * x + b * y = 0 := h i
  have hj : a * z + b * w = 0 := h j
  have ha : a * (x * w - z * y) = 0 := by linear_combination w * hi - y * hj
  have hb : b * (x * w - z * y) = 0 := by linear_combination x * hj - z * hi
  have hcast : x * w - z * y = (determinant d p q i j : R) := by
    simp only [determinant, Int.cast_sub, Int.cast_mul, x, y, z, w]
  rw [hcast] at ha hb
  rcases hdet with hp | hn
  · simpa [hp] using And.intro ha hb
  · simpa [hn] using And.intro ha hb

end Family195
