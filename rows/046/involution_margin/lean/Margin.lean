import Mathlib

set_option autoImplicit false

namespace Family046

def weightPolynomial {K : Type*} [CommRing K] (t : K) : K :=
  3 * t * (1 + t) * (1 + t ^ 2) ^ 2

def generatorPolynomial {K : Type*} [CommRing K] (t : K) : K :=
  3 * t * (1 + t + t ^ 2 + t ^ 3) ^ 2

def paperLower {K : Type*} [Field K] (t : K) : K :=
  3 * t * (1 + t) * (53 / 50) ^ 2

def monodromyMajorant (t : ℚ) (j : ℕ) : ℚ :=
  97 * t * (4 * t) ^ j / (1 - 4 * t)

theorem generator_eq_weight {K : Type*} [CommRing K] (t : K) :
    generatorPolynomial t = (1 + t) * weightPolynomial t := by
  unfold generatorPolynomial weightPolynomial
  ring

theorem weights_eq_polynomial {K : Type*} [CommRing K] (t : K) :
    3 * ((t + t^2 + t^3 + t^4) + (t^3 + t^4 + t^5 + t^6)) =
      weightPolynomial t := by
  unfold weightPolynomial
  ring

theorem margin_at_paper_t :
    let t : ℚ := 49 / 200
    4 * t < 1 ∧
    t ^ 2 - 3 / 50 = 1 / 40000 ∧
    paperLower t = 102817827 / 100000000 ∧
    257 / 250 < paperLower t ∧ paperLower t < weightPolynomial t ∧
    weightPolynomial t = 65806513251003 / 64000000000000 ∧
    1 - generatorPolynomial t + t * weightPolynomial t + 1 / 50 =
      -526513251003 / 64000000000000 ∧
    1 - generatorPolynomial t + t * weightPolynomial t + 1 / 50 < -1 / 125 := by
  norm_num [weightPolynomial, paperLower, generatorPolynomial]

private theorem majorant_antitone : Antitone (monodromyMajorant (49 / 200)) := by
  intro a b hab
  have ht : (4 * (49 / 200) : ℚ) = 49 / 50 := by norm_num
  unfold monodromyMajorant
  rw [ht]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  calc
    (49 / 50 : ℚ) ^ a * (49 / 50 : ℚ) ^ k ≤ (49 / 50 : ℚ) ^ a * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
    _ = _ := mul_one _

private theorem majorant_normal_form (j : ℕ) :
    monodromyMajorant (49 / 200) j = (4753 / 4 : ℚ) * ((49 : ℚ) / 50)^j := by
  unfold monodromyMajorant
  rw [show (4 * (49 / 200) : ℚ) = 49 / 50 by norm_num]
  ring

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
theorem exact_majorant_cutoff (j : ℕ) :
    monodromyMajorant (49 / 200) j < 1 / 100 ↔ 579 ≤ j := by
  have h578 : (1 / 100 : ℚ) ≤ monodromyMajorant (49 / 200) 578 := by
    rw [majorant_normal_form, div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    have h : (50 : ℚ)^578 ≤ 118825 * (49 : ℚ)^578 := by
      exact_mod_cast (by norm_num : (50 : ℕ)^578 ≤ 118825 * (49 : ℕ)^578)
    calc
      (1 / 100 : ℚ) * 50^578 ≤ (1 / 100 : ℚ) * (118825 * 49^578) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have h579 : monodromyMajorant (49 / 200) 579 < 1 / 100 := by
    rw [majorant_normal_form, div_pow, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    have h : 118825 * (49 : ℚ)^579 < (50 : ℚ)^579 := by
      exact_mod_cast (by norm_num : 118825 * (49 : ℕ)^579 < (50 : ℕ)^579)
    calc
      (4753 / 4 : ℚ) * 49^579 = (1 / 100 : ℚ) * (118825 * 49^579) := by ring
      _ < (1 / 100 : ℚ) * 50^579 := mul_lt_mul_of_pos_left h (by positivity)
  constructor
  · intro h
    by_contra hn
    have hj : j ≤ 578 := by omega
    exact (not_lt_of_ge (h578.trans (majorant_antitone hj))) h
  · intro hj
    exact lt_of_le_of_lt (majorant_antitone hj) h579

theorem weight_strictMono : StrictMonoOn (weightPolynomial : ℝ → ℝ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hanon : 0 < (1+x) * (1+x^2)^2 := by positivity
  have hnon : (1+x) * (1+x^2)^2 ≤ (1+y) * (1+y^2)^2 := by
    gcongr
  unfold weightPolynomial
  calc
    3*x*(1+x)*(1+x^2)^2 = (3*x) * ((1+x)*(1+x^2)^2) := by ring
    _ < (3*y) * ((1+x)*(1+x^2)^2) :=
      mul_lt_mul_of_pos_right (by linarith) hanon
    _ ≤ (3*y) * ((1+y)*(1+y^2)^2) := mul_le_mul_of_nonneg_left hnon (by positivity)
    _ = 3*y*(1+y)*(1+y^2)^2 := by ring

theorem lower_strictMono : StrictMonoOn (paperLower : ℝ → ℝ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  unfold paperLower
  nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < 1 + x + y by linarith)]

theorem square_strictMono : StrictMonoOn (fun t : ℝ => t ^ 2) (Set.Ici 0) := by
  intro a ha b hb h
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 < b := lt_of_le_of_lt ha0 h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a + b by linarith)]

/-- The bracket integers are endpoints on the denominator-10^12 grid. -/
def RootInCell (f : ℝ → ℝ) (c : ℝ) (k : ℕ) : Prop :=
    ∃ r : ℝ, (k : ℝ) / 10^12 < r ∧ r < (k + 1 : ℕ) / (10^12 : ℝ) ∧
      0 < r ∧ r < 1 / 4 ∧ f r = c ∧
      ∀ t : ℝ, 0 ≤ t →
        (c < f t ↔ r < t) ∧ (c ≤ f t ↔ r ≤ t) ∧ (f t = c ↔ t = r)

private theorem root_from_signs (f : ℝ → ℝ) (c : ℝ) (k : ℕ) (hf : Continuous f)
    (hm : StrictMonoOn f (Set.Ici 0))
    (hl : f ((k : ℝ) / 10^12) < c)
    (hu : c < f ((k + 1 : ℕ) / (10^12 : ℝ)))
    (hr : (k + 1 : ℕ) / (10^12 : ℝ) < 1 / 4) : RootInCell f c k := by
  let l : ℝ := (k : ℝ) / 10^12
  let u : ℝ := (k + 1 : ℕ) / (10^12 : ℝ)
  have hlo : 0 ≤ l := by positivity
  have hlu : l ≤ u := by dsimp [l,u]; push_cast; linarith
  have hc : c ∈ Set.Icc (f l) (f u) := ⟨hl.le, hu.le⟩
  obtain ⟨r, hru, hrc⟩ := intermediate_value_Icc hlu hf.continuousOn hc
  have hrl : l < r := by
    refine lt_of_le_of_ne hru.1 ?_
    intro he
    have hh : f l < c := hl
    rw [he, hrc] at hh
    exact lt_irrefl _ hh
  have hrr : r < u := by
    refine lt_of_le_of_ne hru.2 ?_
    intro he
    have hh : c < f u := hu
    rw [← he, hrc] at hh
    exact lt_irrefl _ hh
  have hpos : 0 < r := lt_of_le_of_lt hlo hrl
  refine ⟨r, hrl, hrr, hpos, hrr.trans hr, hrc, ?_⟩
  intro t ht
  have hr0 : r ∈ Set.Ici (0 : ℝ) := hpos.le
  have ht0 : t ∈ Set.Ici (0 : ℝ) := ht
  rw [← hrc]
  exact ⟨hm.lt_iff_lt hr0 ht0, hm.le_iff_le hr0 ht0,
    ⟨fun he => hm.injOn ht0 hr0 he, fun he => congrArg f he⟩⟩

theorem threshold_cells :
    RootInCell weightPolynomial 1 240236142538 ∧
    RootInCell weightPolynomial (51 / 50) 243619510542 ∧
    RootInCell weightPolynomial (257 / 250) 244962033879 ∧
    RootInCell paperLower (257 / 250) 244964504822 ∧
    RootInCell (fun t => t ^ 2) (3 / 50) 244948974278 := by
  have hG : Continuous (weightPolynomial : ℝ → ℝ) := by unfold weightPolynomial; fun_prop
  have hB : Continuous (paperLower : ℝ → ℝ) := by unfold paperLower; fun_prop
  refine ⟨root_from_signs _ _ _ hG weight_strictMono ?_ ?_ ?_,
    root_from_signs _ _ _ hG weight_strictMono ?_ ?_ ?_,
    root_from_signs _ _ _ hG weight_strictMono ?_ ?_ ?_,
    root_from_signs _ _ _ hB lower_strictMono ?_ ?_ ?_,
    root_from_signs _ _ _ (by fun_prop) square_strictMono ?_ ?_ ?_⟩ <;>
    norm_num [weightPolynomial, paperLower]

theorem paper_route_threshold :
    ∃ r : ℝ, 244964504822 / 10^12 < r ∧ r < 244964504823 / 10^12 ∧
      paperLower r = 257 / 250 ∧
      ∀ t : ℝ, 0 ≤ t → (3 / 50 < t ^ 2 ∧ 257 / 250 < paperLower t ↔ r < t) := by
  obtain ⟨r, rl, ru, _, _, re, rm⟩ := threshold_cells.2.2.2.1
  obtain ⟨s, _, su, _, _, _, sm⟩ := threshold_cells.2.2.2.2
  have hsr : s < r := by
    exact lt_trans (su.trans_le (by norm_num)) rl
  refine ⟨r, by simpa using rl, by simpa using ru, re, ?_⟩
  intro t ht
  rw [(rm t ht).1, (sm t ht).1]
  exact ⟨And.right, fun h => ⟨hsr.trans h, h⟩⟩

theorem adjustable_reserves (t : ℝ) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      1 - generatorPolynomial t + t * weightPolynomial t + a + b < 0) ↔
      1 < weightPolynomial t := by
  rw [generator_eq_weight]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    nlinarith
  · intro h
    refine ⟨(weightPolynomial t - 1) / 3, (weightPolynomial t - 1) / 3,
      by linarith, by linarith, ?_⟩
    nlinarith

end Family046
