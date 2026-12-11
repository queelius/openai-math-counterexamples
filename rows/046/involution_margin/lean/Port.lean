import Margin
import Relators

set_option autoImplicit false

namespace Family046

/-- The finite polynomial blocks and their direct-sum decomposition. -/
def ExactFrattini : Prop :=
  (∀ a c : Fin 4, shiftLinear a c ≠ 0 →
      checkInvolution a c = true ∧ checkLeading a c = true ∧
      checkBothCoordinates (shiftLinear a c) = true ∧ checkRelatorBasis a c = true) ∧
  Function.LeftInverse recoverEvenAndImage evenPlusImage ∧
  Function.RightInverse recoverEvenAndImage evenPlusImage ∧
  (∀ x : SplitCoefficients, dSplit (dSplit x) = 0) ∧
  (∀ x : SplitCoefficients, dSplit x = 0 ↔ ∃ y : SplitCoefficients, dSplit y = x) ∧
  (∀ x : SplitCoefficients,
    (∃ y : SplitCoefficients, dSplit y = x) ↔ ∃ c : EvenCoefficients, dSplit (c, 0) = x)

/-- The exact polynomial margin, sharp majorant cutoff, and admissible thresholds. -/
def ExactMargin : Prop :=
  (∀ t : ℚ,
    3 * ((t + t^2 + t^3 + t^4) + (t^3 + t^4 + t^5 + t^6)) = weightPolynomial t ∧
      generatorPolynomial t = (1 + t) * weightPolynomial t) ∧
  (let t : ℚ := 49 / 200
   4 * t < 1 ∧ t ^ 2 - 3 / 50 = 1 / 40000 ∧
   paperLower t = 102817827 / 100000000 ∧
   257 / 250 < paperLower t ∧ paperLower t < weightPolynomial t ∧
   weightPolynomial t = 65806513251003 / 64000000000000 ∧
   1 - generatorPolynomial t + t * weightPolynomial t + 1 / 50 =
      -526513251003 / 64000000000000 ∧
   1 - generatorPolynomial t + t * weightPolynomial t + 1 / 50 < -1 / 125) ∧
  (∀ j : ℕ, monodromyMajorant (49 / 200) j < 1 / 100 ↔ 579 ≤ j) ∧
  RootInCell weightPolynomial 1 240236142538 ∧
  RootInCell weightPolynomial (51 / 50) 243619510542 ∧
  RootInCell weightPolynomial (257 / 250) 244962033879 ∧
  RootInCell paperLower (257 / 250) 244964504822 ∧
  RootInCell (fun t => t ^ 2) (3 / 50) 244948974278 ∧
  (∃ r : ℝ, 244964504822 / 10^12 < r ∧ r < 244964504823 / 10^12 ∧
    paperLower r = 257 / 250 ∧
    ∀ t : ℝ, 0 ≤ t → (3 / 50 < t ^ 2 ∧ 257 / 250 < paperLower t ↔ r < t)) ∧
  (∀ t : ℝ, (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    1 - generatorPolynomial t + t * weightPolynomial t + a + b < 0) ↔
    1 < weightPolynomial t)

theorem exact_frattini : ExactFrattini := by
  refine ⟨?_, direct_sum_inverses.1, direct_sum_inverses.2, d_sq_zero,
    kernel_eq_image, image_from_even⟩
  intro a c h
  obtain ⟨hs, hl, hv⟩ := all_admissible_shifts a c h
  exact ⟨hs, hl, hv, relator_basis_checks a c h⟩

theorem exact_margin : ExactMargin := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := threshold_cells
  exact ⟨fun t => ⟨weights_eq_polynomial t, generator_eq_weight t⟩,
    margin_at_paper_t, exact_majorant_cutoff, h1, h2, h3, h4, h5,
    paper_route_threshold, adjustable_reserves⟩

theorem exact_margin_and_frattini : ExactFrattini ∧ ExactMargin :=
  ⟨exact_frattini, exact_margin⟩

end Family046
