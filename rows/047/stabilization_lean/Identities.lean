import Mathlib

/- SPDX-License-Identifier: MIT
   Alexander Richard Towell, with OpenAI Codex assistance.
   OpenAI supplied the cylinder construction. The exact coordinate checks in
   Counterexamples PR #18 are due to Towell with Anthropic Claude assistance. -/

namespace Family047Port

variable {S : Type*} [CommRing S]

@[ext]
structure Point (S : Type*) where
  p : S
  s : S
  u : S
  f : S
  j : S

def Point.x (a : Point S) : S := a.s ^ 2 + a.u ^ 3 + a.p ^ 2 * a.f

def Point.H (a : Point S) : S :=
  a.x ^ 2 * a.f - (1 + 2 * a.s * a.x) * a.j - a.p ^ 2 * a.j ^ 2 - a.p * a.u

def Point.cubeStep (a : Point S) (t : S) : S :=
  let v := a.u + a.p ^ 2 * t
  t * (v ^ 2 + v * a.u + a.u ^ 2)

/-- Shift `u` by `p²t` while keeping the original `x,y,z` fixed. -/
def Point.shift (a : Point S) (t : S) : Point S :=
  let d := a.cubeStep t
  let b := a.s + a.p ^ 2 * a.x * d
  ⟨a.p, b, a.u + a.p ^ 2 * t, a.f - d - a.x * d * (b + a.s), a.j - a.x ^ 2 * d⟩

theorem Point.shift_x (a : Point S) (t : S) : (a.shift t).x = a.x := by
  have cube : (a.u + a.p ^ 2 * t) ^ 3 = a.u ^ 3 + a.p ^ 2 * a.cubeStep t := by
    unfold cubeStep
    ring
  change (a.s + a.p ^ 2 * a.x * a.cubeStep t) ^ 2 +
    (a.u + a.p ^ 2 * t) ^ 3 +
    a.p ^ 2 * (a.f - a.cubeStep t -
      a.x * a.cubeStep t * (a.s + a.p ^ 2 * a.x * a.cubeStep t + a.s)) = a.x
  rw [cube]
  calc
    _ = a.s ^ 2 + a.u ^ 3 + a.p ^ 2 * a.f := by ring
    _ = a.x := rfl

theorem Point.shift_H (a : Point S) (t : S) : (a.shift t).H = a.H - a.p ^ 3 * t := by
  unfold H
  rw [shift_x]
  simp only [shift]
  ring

theorem Point.shift_back (a : Point S) (t : S) : (a.shift t).shift (-t) = a := by
  have hc : (a.shift t).cubeStep (-t) = -a.cubeStep t := by
    unfold cubeStep shift
    dsimp only
    ring
  -- Keep the common cube increment and the invariant x as ring atoms.
  have hx := a.shift_x t
  apply Point.ext
  · rfl
  · change (a.shift t).s + (a.shift t).p ^ 2 * (a.shift t).x *
      (a.shift t).cubeStep (-t) = a.s
    rw [hc, hx]
    simp only [shift]
    ring
  · change (a.u + a.p ^ 2 * t) + a.p ^ 2 * -t = a.u
    ring
  · change (a.shift t).f - (a.shift t).cubeStep (-t) -
      (a.shift t).x * (a.shift t).cubeStep (-t) *
        ((a.shift t).s + (a.shift t).p ^ 2 * (a.shift t).x * (a.shift t).cubeStep (-t) +
          (a.shift t).s) = a.f
    rw [hc, hx]
    simp only [shift]
    ring
  · change (a.shift t).j - (a.shift t).x ^ 2 * (a.shift t).cubeStep (-t) = a.j
    rw [hc, hx]
    simp only [shift]
    ring

def Point.x₀ (pnt : Point S) : S := pnt.s ^ 2 + pnt.u ^ 3

def Point.ell (a : Point S) : S := a.x₀ ^ 2 * a.f - (1 + 2 * a.s * a.x₀) * a.j

def Point.em (a : Point S) : S := (1 - 2 * a.s * a.x₀) * a.f + 4 * a.s ^ 2 * a.j

def fromLinear (p s u l m : S) : Point S :=
  let x₀ := s ^ 2 + u ^ 3
  ⟨p, s, u, 4 * s ^ 2 * l + (1 + 2 * s * x₀) * m, -(1 - 2 * s * x₀) * l + x₀ ^ 2 * m⟩

theorem fromLinear_ell (p s u l m : S) : (fromLinear p s u l m).ell = l := by
  unfold fromLinear Point.ell Point.x₀
  dsimp only
  ring

theorem fromLinear_em (p s u l m : S) : (fromLinear p s u l m).em = m := by
  unfold fromLinear Point.em Point.x₀
  dsimp only
  ring

theorem fromLinear_back (a : Point S) : fromLinear a.p a.s a.u a.ell a.em = a := by
  apply Point.ext
  · rfl
  · rfl
  · rfl
  · unfold fromLinear Point.ell Point.em Point.x₀; dsimp only; ring
  · unfold fromLinear Point.ell Point.em Point.x₀; dsimp only; ring

/- Coefficients of Q in H(L) = L - p u + p² Q(L) + p⁴ F(L)³. -/
def q₀ (s u m : S) : S :=
  let x₀ := s ^ 2 + u ^ 3
  let f₀ := (1 + 2 * s * x₀) * m
  let j₀ := x₀ ^ 2 * m
  2 * x₀ * f₀ ^ 2 - 2 * s * f₀ * j₀ - j₀ ^ 2

def q₁ (s u m l : S) : S :=
  let x₀ := s ^ 2 + u ^ 3
  let f₀ := (1 + 2 * s * x₀) * m
  let j₀ := x₀ ^ 2 * m
  let f₁ := 4 * s ^ 2
  let j₁ := -(1 - 2 * s * x₀)
  (2 * x₀ * f₁ ^ 2 - 2 * s * f₁ * j₁ - j₁ ^ 2) * l +
    (4 * x₀ * f₁ * f₀ - 2 * s * (f₁ * j₀ + f₀ * j₁) - 2 * j₁ * j₀)

def linearF (s u m l : S) : S :=
  4 * s ^ 2 * l + (1 + 2 * s * (s ^ 2 + u ^ 3)) * m

theorem fromLinear_H (p s u l m : S) :
    (fromLinear p s u l m).H =
      l - p * u + p ^ 2 * (q₀ s u m + l * q₁ s u m l) + p ^ 4 * (linearF s u m l) ^ 3 := by
  unfold fromLinear Point.H Point.x q₀ q₁ linearF
  dsimp only
  ring

def h (p s u m l w : S) : S :=
  u - p * (q₀ s u m + l * q₁ s u m l) - p ^ 3 * (linearF s u m l) ^ 3 - p ^ 2 * w

def newE (p s u m l w : S) : S :=
  -w - p * (linearF s u m l) ^ 3 - q₁ s u m l * h p s u m l w

def hOfE (p s u m e : S) : S := u - p * q₀ s u m + p ^ 2 * e

def ellOfE (p s u m e : S) : S := p * hOfE p s u m e

def wOfE (p s u m e : S) : S :=
  -e - p * (linearF s u m (ellOfE p s u m e)) ^ 3 -
    q₁ s u m (ellOfE p s u m e) * hOfE p s u m e

theorem h_forward (p s u m e : S) :
    h p s u m (ellOfE p s u m e) (wOfE p s u m e) = hOfE p s u m e := by
  unfold h wOfE
  nth_rw 1 [ellOfE]
  unfold hOfE
  ring

theorem newE_forward (p s u m e : S) :
    newE p s u m (ellOfE p s u m e) (wOfE p s u m e) = e := by
  unfold newE
  rw [h_forward]
  unfold wOfE
  ring

theorem relation_iff (p s u m l w : S) :
    (fromLinear p s u l m).H + p ^ 3 * w = 0 ↔ l = p * h p s u m l w := by
  have hd : (fromLinear p s u l m).H + p ^ 3 * w = l - p * h p s u m l w := by
    rw [fromLinear_H]
    unfold h
    ring
  rw [hd, sub_eq_zero]

theorem h_backward (p s u m l w : S) (hz : l = p * h p s u m l w) :
    hOfE p s u m (newE p s u m l w) = h p s u m l w := by
  unfold hOfE newE
  let x := h p s u m l w
  change u - p * q₀ s u m + p ^ 2 *
    (-w - p * (linearF s u m l) ^ 3 - q₁ s u m l * x) = x
  have hx : p * x = l := hz.symm
  calc
    _ = u - p * (q₀ s u m + (p * x) * q₁ s u m l) -
      p ^ 3 * (linearF s u m l) ^ 3 - p ^ 2 * w := by ring
    _ = x := by rw [hx]; rfl

theorem ell_backward (p s u m l w : S) (hz : l = p * h p s u m l w) :
    ellOfE p s u m (newE p s u m l w) = l := by
  rw [ellOfE, h_backward p s u m l w hz, ← hz]

theorem w_backward (p s u m l w : S) (hz : l = p * h p s u m l w) :
    wOfE p s u m (newE p s u m l w) = w := by
  unfold wOfE
  rw [ell_backward p s u m l w hz, h_backward p s u m l w hz]
  unfold newE
  ring

section Maps

variable {B T : Type*} [CommRing B] [CommRing T] [Algebra B S] [Algebra B T]
  (f : S →ₐ[B] T)

def Point.map (a : Point S) : Point T := ⟨f a.p, f a.s, f a.u, f a.f, f a.j⟩

@[simp] theorem Point.map_p (a : Point S) : (a.map f).p = f a.p := rfl
@[simp] theorem Point.map_s (a : Point S) : (a.map f).s = f a.s := rfl
@[simp] theorem Point.map_u (a : Point S) : (a.map f).u = f a.u := rfl
@[simp] theorem Point.map_f (a : Point S) : (a.map f).f = f a.f := rfl
@[simp] theorem Point.map_j (a : Point S) : (a.map f).j = f a.j := rfl

@[simp] theorem Point.map_H (a : Point S) : f a.H = (a.map f).H := by
  simp [map_ofNat, H, x]

@[simp] theorem Point.map_shift (a : Point S) (t : S) :
    (a.shift t).map f = (a.map f).shift (f t) := by
  apply Point.ext <;> simp [shift, cubeStep, x]

@[simp] theorem Point.map_ell (a : Point S) : f a.ell = (a.map f).ell := by
  simp [map_ofNat, ell, x₀]

@[simp] theorem Point.map_em (a : Point S) : f a.em = (a.map f).em := by
  simp [map_ofNat, em, x₀]

@[simp] theorem map_fromLinear (p s u l m : S) :
    (fromLinear p s u l m).map f = fromLinear (f p) (f s) (f u) (f l) (f m) := by
  apply Point.ext <;> simp [map_ofNat, fromLinear]

@[simp] theorem map_newE (p s u m l w : S) :
    f (newE p s u m l w) = newE (f p) (f s) (f u) (f m) (f l) (f w) := by
  simp [map_ofNat, newE, h, q₀, q₁, linearF]

@[simp] theorem map_ellOfE (p s u m e : S) :
    f (ellOfE p s u m e) = ellOfE (f p) (f s) (f u) (f m) (f e) := by
  simp [map_ofNat, ellOfE, hOfE, q₀]

@[simp] theorem map_wOfE (p s u m e : S) :
    f (wOfE p s u m e) = wOfE (f p) (f s) (f u) (f m) (f e) := by
  simp [map_ofNat, wOfE, ellOfE, hOfE, q₀, q₁, linearF]

end Maps

end Family047Port
