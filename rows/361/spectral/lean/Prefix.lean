/- SPDX-License-Identifier: Apache-2.0
The exact rational prefix identities below derive from OpenAI Math
Counting.lean, commit 3344da59991ed94f9ba711217b29c1d760badfa6.
This adaptation checks Alexander Richard Towell's partial-group certificate.
-/
import Mathlib

namespace Family361

noncomputable section
open scoped BigOperators

namespace Prefix

/-- The binomial polynomial, evaluated in exact rational arithmetic. -/
def binomRat (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => binomRat x k * (x-k)/(k+1)

lemma binomRat_eq_pochhammer (x : ℚ) (k : ℕ) :
    binomRat x k = (descPochhammer ℚ k).eval x / k.factorial := by
  induction k with
  | zero => simp [binomRat]
  | succ k ih =>
    rw [binomRat,ih,descPochhammer_succ_eval,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hn : (k.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk : (k:ℚ)+1 ≠ 0 := by positivity
    field_simp

lemma binomRat_nat (n k : ℕ) : binomRat n k = (n.choose k : ℚ) := by
  rw [binomRat_eq_pochhammer,Nat.cast_choose_eq_descPochhammer_div]

lemma binomRat_step (x : ℚ) (k : ℕ) :
    binomRat (x+1) (k+1) = binomRat x (k+1)+binomRat x k := by
  induction k with
  | zero => simp [binomRat]
  | succ k ih =>
    rw [binomRat,ih]
    simp only [binomRat,Nat.cast_add,Nat.cast_one]
    have h1 : (k:ℚ)+1 ≠ 0 := by positivity
    have h2 : (k:ℚ)+1+1 ≠ 0 := by positivity
    field_simp
    ring

lemma binomRat_difference (x : ℚ) (k : ℕ) :
    binomRat (x+1) (k+1)-binomRat x (k+1) = binomRat x k := by
  rw [binomRat_step]; ring

/-- Coefficients in the exact degree-six reflected Vandermonde expansion. -/
def prefixCoefficient (l : ℚ) (j : ℕ) : ℚ :=
  (-1)^j * binomRat (l+6-j) (6-j) * ((6+j).choose 6 : ℚ)

/-- An exact antiderivative of the harmonic multiplicity kernel for s=8. -/
def countPrefix (l x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 7,prefixCoefficient l j * binomRat (x+7) (7+j)

lemma binomRat_product_six (x : ℚ) (j : ℕ) (hj : j < 7) :
    binomRat (x+6) (6+j) * ((6+j).choose 6 : ℚ) =
      binomRat (x+6) 6 * binomRat x j := by
  interval_cases j <;> norm_num [binomRat,Nat.choose] <;> ring

lemma reflected_binomial_six (l x : ℚ) :
    (∑ j ∈ Finset.range 7,(-1:ℚ)^j*binomRat (l+6-j) (6-j)*binomRat x j) =
      binomRat (l-x+6) 6 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [binomRat]
  ring

lemma reflected_vandermonde_six (l x : ℚ) :
    (∑ j ∈ Finset.range 7,prefixCoefficient l j * binomRat (x+6) (6+j)) =
      binomRat (x+6) 6 * binomRat (l-x+6) 6 := by
  rw [← reflected_binomial_six l x,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he := binomRat_product_six x j (Finset.mem_range.1 hj)
  unfold prefixCoefficient
  linear_combination (-1:ℚ)^j*binomRat (l+6-j) (6-j)*he

lemma countPrefix_difference (l x : ℚ) :
    countPrefix l x-countPrefix l (x-1) =
      binomRat (x+6) 6 * binomRat (l-x+6) 6 := by
  simp only [countPrefix,← Finset.sum_sub_distrib,← mul_sub]
  have he (j : ℕ) : binomRat (x+7) (7+j)-binomRat (x-1+7) (7+j) =
      binomRat (x+6) (6+j) := by
    rw [show x+7=(x+6)+1 by ring,show x-1+7=x+6 by ring,
      show 7+j=(6+j)+1 by omega,binomRat_difference]
  simp_rw [he]
  exact reflected_vandermonde_six l x

lemma countPrefix_neg_one (l : ℚ) : countPrefix l (-1) = 0 := by
  unfold countPrefix
  apply Finset.sum_eq_zero
  intro j _
  have hz : binomRat (6:ℚ) (7+j) = 0 := by
    rw [show (6:ℚ) = ((6:ℕ):ℚ) from rfl,binomRat_nat,
      Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  norm_num only at *
  rw [hz,mul_zero]

end Prefix

end

noncomputable section
open scoped BigOperators

namespace Prefix
open scoped BigOperators

lemma binomRat_mul_succ (x : ℚ) (k : ℕ) :
    ((k:ℚ)+1)*binomRat x (k+1) = (x-k)*binomRat x k := by
  rw [binomRat]
  have hk : (k:ℚ)+1 ≠ 0 := by positivity
  field_simp

lemma shifted_binom_difference (x : ℚ) (k : ℕ) :
    binomRat (x+7) (k+1)-binomRat (x-1+7) (k+1) =
      binomRat (x+6) k := by
  rw [show x+7=(x+6)+1 by ring,show x-1+7=x+6 by ring,binomRat_difference]

def chargePrimitive (l x : ℚ) (j : ℕ) : ℚ :=
  (l-2*j)^2*binomRat (x+7) (7+j)+
  4*(7+j)*(2*j+1-l)*binomRat (x+7) (8+j)+
  4*(7+j)*(8+j)*binomRat (x+7) (9+j)

lemma chargePrimitive_difference (l x : ℚ) (j : ℕ) :
    chargePrimitive l x j-chargePrimitive l (x-1) j =
      (l-2*x)^2*binomRat (x+6) (6+j) := by
  have hd0 : binomRat (x+7) (7+j)-binomRat (x-1+7) (7+j) =
      binomRat (x+6) (6+j) := by
    simpa only [show (6+j)+1=7+j by omega] using shifted_binom_difference x (6+j)
  have hd1 : binomRat (x+7) (8+j)-binomRat (x-1+7) (8+j) =
      binomRat (x+6) (7+j) := by
    simpa only [show (7+j)+1=8+j by omega] using shifted_binom_difference x (7+j)
  have hd2 : binomRat (x+7) (9+j)-binomRat (x-1+7) (9+j) =
      binomRat (x+6) (8+j) := by
    simpa only [show (8+j)+1=9+j by omega] using shifted_binom_difference x (8+j)
  have h7 : (7+(j:ℚ))*binomRat (x+6) (7+j) =
      (x-j)*binomRat (x+6) (6+j) := by
    have h := binomRat_mul_succ (x+6) (6+j)
    simpa only [Nat.cast_add,Nat.cast_ofNat,show (6+j)+1=7+j by omega,
      show (6:ℚ)+j+1=7+j by ring,show x+6-(6+j)=x-j by ring] using h
  have h8 : (8+(j:ℚ))*binomRat (x+6) (8+j) =
      (x-j-1)*binomRat (x+6) (7+j) := by
    have h := binomRat_mul_succ (x+6) (7+j)
    simpa only [Nat.cast_add,Nat.cast_ofNat,show (7+j)+1=8+j by omega,
      show (7:ℚ)+j+1=8+j by ring,show x+6-(7+j)=x-j-1 by ring] using h
  unfold chargePrimitive
  linear_combination (l-2*j)^2*hd0+4*(7+j)*(2*j+1-l)*hd1+
    4*(7+j)*(8+j)*hd2+4*(7+j)*h8+4*(x+j-l)*h7

def chargePrefix (l x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 7,prefixCoefficient l j * chargePrimitive l x j

lemma chargePrefix_difference (l x : ℚ) :
    chargePrefix l x-chargePrefix l (x-1) =
      (l-2*x)^2*(binomRat (x+6) 6 * binomRat (l-x+6) 6) := by
  simp only [chargePrefix,← Finset.sum_sub_distrib,← mul_sub,chargePrimitive_difference]
  rw [← reflected_vandermonde_six l x,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma chargePrefix_neg_one (l : ℚ) : chargePrefix l (-1) = 0 := by
  unfold chargePrefix
  apply Finset.sum_eq_zero
  intro j _
  have hz (a : ℕ) (ha : 6 < a) : binomRat (6:ℚ) a = 0 := by
    rw [show (6:ℚ) = ((6:ℕ):ℚ) from rfl,binomRat_nat,
      Nat.choose_eq_zero_of_lt ha]
    rfl
  norm_num only [chargePrimitive]
  rw [hz (7+j) (by omega),hz (8+j) (by omega),hz (9+j) (by omega)]
  ring

/-- Exact finite prefix sum, with no asymptotic approximation. -/
lemma countPrefix_sum (l : ℚ) (b : ℕ) :
    countPrefix l b = ∑ i ∈ Finset.range (b+1),binomRat (i+6) 6*binomRat (l-i+6) 6 := by
  induction b with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,sub_zero,Finset.sum_range_one,
      countPrefix_neg_one,sub_zero,zero_sub] using countPrefix_difference l 0
  | succ b ih =>
    rw [Finset.sum_range_succ,← ih]
    have h := countPrefix_difference l (b+1)
    norm_num only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at *
    linear_combination h

lemma chargePrefix_sum (l : ℚ) (b : ℕ) :
    chargePrefix l b = ∑ i ∈ Finset.range (b+1),
      (l-2*i)^2*(binomRat (i+6) 6*binomRat (l-i+6) 6) := by
  induction b with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,sub_zero,Finset.sum_range_one,
      countPrefix_neg_one,chargePrefix_neg_one,sub_zero,zero_sub,mul_zero]
      using chargePrefix_difference l 0
  | succ b ih =>
    rw [Finset.sum_range_succ,← ih]
    have h := chargePrefix_difference l (b+1)
    norm_num only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at *
    linear_combination h

end Prefix

end

noncomputable section
open scoped BigOperators

namespace Prefix

end Prefix

end

end Family361

namespace Family361

open scoped BigOperators
open Prefix

def multiplicity (l b : ℕ) : ℚ :=
  ((l:ℚ)+7)/7 * (binomRat (b+6) 6 * binomRat ((l:ℚ)-b+6) 6)

lemma multiplicity_literal {l b : ℕ} (hb : b ≤ l) :
    multiplicity l b =
      ((b+7).choose 7:ℚ)*((l-b+7).choose 7:ℚ) -
        ((b+6).choose 7:ℚ)*((l-b+6).choose 7:ℚ) := by
  simp only [← binomRat_nat, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hb]
  have h0 (x : ℚ) : binomRat (x+6) 7 = binomRat (x+6) 6 * x / 7 := by
    rw [show (7 : ℕ) = 6+1 by decide, binomRat]
    norm_num only [Nat.cast_ofNat]
    ring
  have h1 (x : ℚ) : binomRat (x+7) 7 = binomRat (x+6) 6 * (x+7)/7 := by
    rw [show x+7 = (x+6)+1 by ring, show (7 : ℕ) = 6+1 by decide, binomRat_step, h0]
    ring
  rw [h1, h1, h0, h0]
  unfold multiplicity
  ring

def paired (l b : ℕ) : ℚ :=
  if 2*b=l then multiplicity l b else 2*multiplicity l b

def charge (l b : ℕ) : ℚ := ((l:ℚ)-2*b)^2

def eigenNumerator (l b : ℕ) : ℚ :=
  100000 * (101*(l:ℚ)*(l+14)-charge l b)

def eigenScale : ℚ := 101*99853

def threshold : ℚ := eigenScale*50000*(50000+14)

/-- Counts a full prefix, subtracting one copy if the even middle group is included. -/
def prefixCount (l groups : ℕ) : ℚ :=
  2*((l:ℚ)+7)/7 * countPrefix l ((groups:ℚ)-1) -
    if 0 < groups ∧ 2*(groups-1)=l then multiplicity l (groups-1) else 0

def prefixCharge (l groups : ℕ) : ℚ :=
  2*((l:ℚ)+7)/7 * chargePrefix l ((groups:ℚ)-1)

def prefixWeight (l groups : ℕ) : ℚ :=
  100000 * (101*(l:ℚ)*(l+14) * prefixCount l groups - prefixCharge l groups)

def selectionWeight (l groups take : ℕ) : ℚ :=
  prefixWeight l groups + take * eigenNumerator l groups

def selectionCount (l groups take : ℕ) : ℚ :=
  prefixCount l groups + take

def totalThrough (l : ℕ) : ℚ := binomRat (l+15) 15 + binomRat (l+14) 15

def dimension (l : ℕ) : ℚ := binomRat (l+15) 15 - binomRat (l+13) 15

theorem total_dimension (l : ℕ) : ∑ i ∈ Finset.range (l+1), dimension i = totalThrough l := by
  induction l with
  | zero => norm_num [totalThrough, dimension, binomRat]
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    unfold dimension totalThrough
    push_cast
    rw [show (l:ℚ)+1+13 = l+14 by ring, show (l:ℚ)+1+14 = l+15 by ring]
    ring

/-- The weighted mean implication, proved by expanding at the threshold. -/
theorem weighted_mean (s : Finset ℕ) (w d : ℕ → ℝ) (p k : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : 0 ≤ 2*k+p)
    (h : (∑ i ∈ s, w i*(d i*(d i+p))) < k*(k+p)*(∑ i ∈ s, w i)) :
    (∑ i ∈ s, w i*d i) < k*(∑ i ∈ s, w i) := by
  by_contra! hc
  have hz : 0 ≤ ∑ i ∈ s, w i * (d i-k)^2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hlin := mul_nonneg hs (sub_nonneg.mpr hc)
  have identity :
      (∑ i ∈ s, w i*(d i*(d i+p))) - k*(k+p)*(∑ i ∈ s, w i) =
        (2*k+p)*((∑ i ∈ s, w i*d i)-k*(∑ i ∈ s, w i)) +
          ∑ i ∈ s, w i*(d i-k)^2 := by
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [h, hlin, hz, identity]


lemma prefixCount_eq_sum {l groups : ℕ} (hg : groups ≤ l/2+1) :
    prefixCount l groups = ∑ b ∈ Finset.range groups, paired l b := by
  induction groups with
  | zero => simp [prefixCount, countPrefix_neg_one]
  | succ g ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    unfold prefixCount paired
    have hprev : ¬(0 < g ∧ 2*(g-1)=l) := by omega
    rw [if_neg hprev]
    simp only [Nat.succ_sub_one, Nat.zero_lt_succ, true_and, Nat.cast_succ, add_sub_cancel_right]
    have h := countPrefix_difference (l:ℚ) (g:ℚ)
    by_cases hm : 2*g=l
    · rw [if_pos hm, if_pos hm]
      unfold multiplicity
      linear_combination (2*((l:ℚ)+7)/7)*h
    · rw [if_neg hm, if_neg hm]
      unfold multiplicity
      linear_combination (2*((l:ℚ)+7)/7)*h

lemma prefixCharge_eq_sum (l groups : ℕ) :
    prefixCharge l groups = ∑ b ∈ Finset.range groups, paired l b * charge l b := by
  induction groups with
  | zero => simp [prefixCharge, chargePrefix_neg_one]
  | succ g ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold prefixCharge paired charge
    simp only [Nat.cast_succ, add_sub_cancel_right]
    have h := chargePrefix_difference (l:ℚ) (g:ℚ)
    by_cases hm : 2*g=l
    · rw [if_pos hm]
      have he : (l:ℚ) = 2*(g:ℚ) := by exact_mod_cast hm.symm
      have hz : ((l:ℚ)-2*g)^2 = 0 := by rw [he, sub_self, zero_pow (by decide : 2 ≠ 0)]
      have hzero : chargePrefix l g - chargePrefix l ((g:ℚ)-1) = 0 := by
        rw [h, hz, zero_mul]
      rw [sub_eq_zero.mp hzero, hz, mul_zero, add_zero]
    · rw [if_neg hm]
      unfold multiplicity
      linear_combination (2*((l:ℚ)+7)/7)*h

lemma prefixWeight_eq_sum {l groups : ℕ} (hg : groups ≤ l/2+1) :
    prefixWeight l groups = ∑ b ∈ Finset.range groups, paired l b * eigenNumerator l b := by
  simp only [prefixWeight, prefixCount_eq_sum hg, prefixCharge_eq_sum, eigenNumerator,
    Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma low_eigen_bound {l : ℕ} (hl : l ≤ 49963) (b : ℕ) :
    eigenNumerator l b < threshold := by
  have ha : (l:ℚ) ≤ 49963 := by exact_mod_cast hl
  have hb : (l:ℚ)+14 ≤ 49963+14 := by linarith only [ha]
  have hc := mul_le_mul ha hb (by positivity : 0 ≤ (l:ℚ)+14) (by norm_num : (0:ℚ) ≤ 49963)
  have hz := sq_nonneg ((l:ℚ)-2*b)
  unfold eigenNumerator threshold eigenScale charge
  nlinarith only [hc, hz]



set_option maxHeartbeats 1200000 in
lemma dimension_eq_multiplicity_sum (l : ℕ) :
    dimension l = ∑ b ∈ Finset.range (l+1), multiplicity l b := by
  have hx : dimension l = (((l:ℚ)+7)/7) * countPrefix l l := by
    unfold dimension countPrefix prefixCoefficient
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [binomRat, Nat.choose]
    ring_nf
  simp only [hx, countPrefix_sum, Finset.mul_sum, multiplicity]

lemma multiplicity_nonneg {l b : ℕ} (hb : b ≤ l) : 0 ≤ multiplicity l b := by
  unfold multiplicity
  rw [show (b:ℚ)+6 = ((b+6:ℕ):ℚ) by push_cast; rfl,
      show (l:ℚ)-b+6 = ((l-b+6:ℕ):ℚ) by push_cast [Nat.cast_sub hb]; rfl]
  rw [binomRat_nat, binomRat_nat]
  positivity

lemma multiplicity_pos {l b : ℕ} (hb : b ≤ l) : 0 < multiplicity l b := by
  unfold multiplicity
  rw [show (b:ℚ)+6 = ((b+6:ℕ):ℚ) by push_cast; rfl,
      show (l:ℚ)-b+6 = ((l-b+6:ℕ):ℚ) by push_cast [Nat.cast_sub hb]; rfl]
  rw [binomRat_nat, binomRat_nat]
  have h₁ : 0 < (b+6).choose 6 := Nat.choose_pos (by omega)
  have h₂ : 0 < (l-b+6).choose 6 := Nat.choose_pos (by omega)
  positivity

lemma multiplicity_symm {l b : ℕ} (hb : b ≤ l) :
    multiplicity l (l-b) = multiplicity l b := by
  unfold multiplicity
  push_cast [Nat.cast_sub hb]
  rw [show (l:ℚ)-((l:ℚ)-b)+6 = b+6 by ring]
  ring

lemma dimension_pos (l : ℕ) : 0 < dimension l := by
  rw [dimension_eq_multiplicity_sum]
  apply Finset.sum_pos' (fun i hi => multiplicity_nonneg (Finset.mem_range_succ_iff.mp hi))
  exact ⟨0, Finset.mem_range.mpr (by omega), multiplicity_pos (by omega)⟩

lemma full_degree_mean {l : ℕ} (hl : l ≤ 49963) :
    (∑ b ∈ Finset.range (l+1), multiplicity l b * eigenNumerator l b) <
      threshold*dimension l := by
  rw [dimension_eq_multiplicity_sum, Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro i hi
    have hb : i ≤ l := Finset.mem_range_succ_iff.mp hi
    rw [mul_comm threshold]
    exact (mul_lt_mul_of_pos_left (low_eigen_bound hl i) (multiplicity_pos hb)).le
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    rw [mul_comm threshold]
    exact mul_lt_mul_of_pos_left (low_eigen_bound hl 0) (multiplicity_pos (by omega))

lemma low_total : ∑ l ∈ Finset.Ico 2 49964, dimension l = totalThrough 49963 - 17 := by
  have h := Finset.sum_range_add_sum_Ico dimension (show 2 ≤ 49964 by decide)
  have h0 : (∑ l ∈ Finset.range 2, dimension l) = 17 := by
    norm_num [dimension, Finset.sum_range_succ, binomRat]
  rw [h0, total_dimension 49963] at h
  linarith


end Family361
