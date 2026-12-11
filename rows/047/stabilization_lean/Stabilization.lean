import Target
import Identities

/- SPDX-License-Identifier: MIT
   Alexander Richard Towell, with OpenAI Codex assistance.
   OpenAI supplied the cylinder construction. The exact coordinate checks in
   Counterexamples PR #18 are due to Towell with Anthropic Claude assistance. -/

namespace Family047Port

noncomputable section

open MvPolynomial

private def pointAt {S : Type*} (f : Variable → S) : Point S :=
  ⟨f .p, f .s, f .u, f .F, f .J⟩

private def Point.coordinate {S : Type*} (a : Point S) : Variable → S
  | .p => a.p
  | .s => a.s
  | .u => a.u
  | .F => a.f
  | .J => a.j

@[simp] private theorem pointAt_coordinate {S : Type*} (a : Point S) :
    pointAt a.coordinate = a := by cases a; rfl

variable (R : Type*) [CommRing R]

private abbrev Cylinder := Polynomial (SourceRing R)
private abbrev FreeRing := MvPolynomial (Fin 5) R

private def sourceProjection : MvPolynomial Variable R →ₐ[R] SourceRing R :=
  Ideal.Quotient.mkₐ R (Ideal.span {definingPolynomial R})

private theorem sourceProjection_H : sourceProjection R (definingPolynomial R) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem aeval_H {S : Type*} [CommRing S] [Algebra R S] (f : Variable → S) :
    aeval f (definingPolynomial R) = (pointAt f).H := by
  simp [definingPolynomial, Point.H, Point.x, pointAt, map_ofNat]

private def sourceCoordinate : Variable → Cylinder R :=
  fun i => Polynomial.C (sourceProjection R (X i))

private def sourcePoint : Point (Cylinder R) := pointAt (sourceCoordinate R)

private theorem sourcePoint_H : (sourcePoint R).H = 0 := by
  have heval :
      aeval (sourceCoordinate R) =
        (Polynomial.CAlgHom (R := R)).comp (sourceProjection R) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [sourceCoordinate]
  rw [sourcePoint, ← aeval_H R, heval, AlgHom.comp_apply, sourceProjection_H, map_zero]

private def middle : Point (Cylinder R) := (sourcePoint R).shift Polynomial.X

private def freeL : FreeRing R := ellOfE (X 0) (X 1) (X 2) (X 3) (X 4)
private def freeW : FreeRing R := wOfE (X 0) (X 1) (X 2) (X 3) (X 4)

private def freePoint : Point (FreeRing R) :=
  fromLinear (X 0) (X 1) (X 2) (freeL R) (X 3)

private def imagePoint : Point (FreeRing R) := (freePoint R).shift (-freeW R)

private theorem imagePoint_H : (imagePoint R).H = 0 := by
  rw [imagePoint, Point.shift_H, mul_neg, sub_neg_eq_add]
  change (fromLinear (X 0) (X 1) (X 2) (freeL R) (X 3)).H + (X 0) ^ 3 * freeW R = 0
  rw [relation_iff]
  unfold freeL freeW
  rw [h_forward]
  rfl

private def coeffMap : SourceRing R →ₐ[R] FreeRing R :=
  let f := aeval (imagePoint R).coordinate
  Ideal.Quotient.liftₐ (Ideal.span {definingPolynomial R}) f fun a ha =>
    (show Ideal.span {definingPolynomial R} ≤ RingHom.ker f.toRingHom from
      Ideal.span_le.mpr (by
        intro x hx
        obtain rfl := Set.mem_singleton_iff.mp hx
        change aeval (imagePoint R).coordinate (definingPolynomial R) = 0
        rw [aeval_H R, pointAt_coordinate, imagePoint_H])) ha

@[simp] private theorem coeffMap_projection_X (i : Variable) :
    coeffMap R (sourceProjection R (X i)) = (imagePoint R).coordinate i := by
  change aeval (imagePoint R).coordinate (X i) = _
  exact aeval_X _ _

private def forward : Cylinder R →ₐ[R] FreeRing R :=
  Polynomial.aevalTower (coeffMap R) (freeW R)

@[simp] private theorem forward_X : forward R Polynomial.X = freeW R := by simp [forward]

private theorem forward_coordinate (i : Variable) :
    forward R (sourceCoordinate R i) = (imagePoint R).coordinate i := by
  rw [sourceCoordinate, forward, Polynomial.aevalTower_C, coeffMap_projection_X]

private theorem forward_point :
    (sourcePoint R).map (forward R) = imagePoint R := by
  apply Point.ext
  · exact forward_coordinate R .p
  · exact forward_coordinate R .s
  · exact forward_coordinate R .u
  · exact forward_coordinate R .F
  · exact forward_coordinate R .J

private theorem forward_middle :
    (middle R).map (forward R) = freePoint R := by
  rw [middle, Point.map_shift, forward_point]
  change ((freePoint R).shift (-freeW R)).shift (forward R Polynomial.X) = _
  simpa only [forward_X, neg_neg] using (freePoint R).shift_back (-freeW R)

private def backwardCoordinate : Fin 5 → Cylinder R :=
  ![(middle R).p, (middle R).s, (middle R).u, (middle R).em,
    newE (middle R).p (middle R).s (middle R).u (middle R).em (middle R).ell Polynomial.X]

private def backward : FreeRing R →ₐ[R] Cylinder R :=
  aeval (backwardCoordinate R)

@[simp] private theorem backward_X (i : Fin 5) :
    backward R (X i) = backwardCoordinate R i := by simp [backward]

private theorem backward_X0 : backward R (X 0) = (middle R).p := by rw [backward_X]; rfl
private theorem backward_X1 : backward R (X 1) = (middle R).s := by rw [backward_X]; rfl
private theorem backward_X2 : backward R (X 2) = (middle R).u := by rw [backward_X]; rfl
private theorem backward_X3 : backward R (X 3) = (middle R).em := by rw [backward_X]; rfl
private theorem backward_X4 :
    backward R (X 4) =
      newE (middle R).p (middle R).s (middle R).u (middle R).em (middle R).ell Polynomial.X := by
  rw [backward_X]
  rfl

private theorem forward_ell : forward R (middle R).ell = freeL R := by
  rw [Point.map_ell (forward R) (middle R), forward_middle]
  exact fromLinear_ell _ _ _ _ _

private theorem forward_em : forward R (middle R).em = X 3 := by
  rw [Point.map_em (forward R) (middle R), forward_middle]
  exact fromLinear_em _ _ _ _ _

private theorem forward_p : forward R (middle R).p = X 0 :=
  congrArg Point.p (forward_middle R)

private theorem forward_s : forward R (middle R).s = X 1 :=
  congrArg Point.s (forward_middle R)

private theorem forward_u : forward R (middle R).u = X 2 :=
  congrArg Point.u (forward_middle R)

private theorem forward_backward :
    (forward R).comp (backward R) = AlgHom.id R (FreeRing R) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, backward_X]
  fin_cases i
  · exact forward_p R
  · exact forward_s R
  · exact forward_u R
  · exact forward_em R
  · change forward R
        (newE (middle R).p (middle R).s (middle R).u (middle R).em (middle R).ell Polynomial.X) = X 4
    rw [map_newE (B := R) (S := Cylinder R) (T := FreeRing R) (forward R)
      (middle R).p (middle R).s (middle R).u (middle R).em (middle R).ell Polynomial.X]
    simp only [forward_p, forward_s, forward_u, forward_em, forward_ell,
      forward_X, freeL, freeW, newE_forward]

private theorem middle_relation :
    (middle R).ell = (middle R).p * h (middle R).p (middle R).s (middle R).u
      (middle R).em (middle R).ell Polynomial.X := by
  apply (relation_iff _ _ _ _ _ _).mp
  rw [fromLinear_back, middle, Point.shift_H, sourcePoint_H]
  change 0 - (sourcePoint R).p ^ 3 * Polynomial.X + (sourcePoint R).p ^ 3 * Polynomial.X = 0
  ring

private theorem backward_L : backward R (freeL R) = (middle R).ell := by
  unfold freeL
  rw [map_ellOfE (B := R) (S := FreeRing R) (T := Cylinder R) (backward R)
    (X 0) (X 1) (X 2) (X 3) (X 4)]
  rw [backward_X0, backward_X1, backward_X2, backward_X3, backward_X4]
  exact ell_backward (middle R).p (middle R).s (middle R).u (middle R).em
    (middle R).ell Polynomial.X (middle_relation R)

private theorem backward_W : backward R (freeW R) = Polynomial.X := by
  unfold freeW
  rw [map_wOfE (B := R) (S := FreeRing R) (T := Cylinder R) (backward R)
    (X 0) (X 1) (X 2) (X 3) (X 4)]
  rw [backward_X0, backward_X1, backward_X2, backward_X3, backward_X4]
  exact w_backward (middle R).p (middle R).s (middle R).u (middle R).em
    (middle R).ell Polynomial.X (middle_relation R)

private theorem backward_point :
    (freePoint R).map (backward R) = middle R := by
  rw [freePoint, map_fromLinear]
  rw [backward_X0, backward_X1, backward_X2, backward_L, backward_X3]
  exact fromLinear_back (middle R)

private theorem backward_image :
    (imagePoint R).map (backward R) = sourcePoint R := by
  rw [imagePoint, Point.map_shift, backward_point, map_neg]
  simp only [backward_W, middle, Point.shift_back]

private theorem backward_forward :
    (backward R).comp (forward R) = AlgHom.id R (Cylinder R) := by
  apply Polynomial.algHom_ext'
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change backward R (forward R (sourceCoordinate R i)) = sourceCoordinate R i
    rw [forward_coordinate]
    have hi := congrArg (fun a : Point (Cylinder R) => a.coordinate i) (backward_image R)
    cases i <;> simpa only [Point.coordinate, Point.map_p, Point.map_s, Point.map_u,
      Point.map_f, Point.map_j, sourcePoint, pointAt, sourceCoordinate]
      using hi
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, forward_X, backward_W]

/-- Explicit cylinder isomorphism over any commutative coefficient ring. -/
def cylinderEquiv : Polynomial (SourceRing R) ≃ₐ[R] MvPolynomial (Fin 5) R :=
  AlgEquiv.ofAlgHom (forward R) (backward R) (forward_backward R) (backward_forward R)

theorem stabilization : Stabilization R := ⟨cylinderEquiv R⟩

#print axioms stabilization

end
end Family047Port
