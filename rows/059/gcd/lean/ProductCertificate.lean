/-
Copyright (c) 2026 Alexander Richard Towell. All rights reserved.
Released under the MIT license in the parent packet.
Alexander Richard Towell, with substantial OpenAI Codex assistance.
-/
import Mathlib

namespace Family059

/-- A natural base and a signed exponent, represented without evaluating the power. -/
abbrev WeightedBase := ℕ × ℤ

/-- Interpret even the unused zero base as a unit so exponent addition is always valid. -/
def baseValue (n : ℕ) : ℚ := (max n 1 : ℕ)

private theorem baseValue_of_pos {n : ℕ} (h : 0 < n) : baseValue n = (n : ℚ) := by
  rw [baseValue, max_eq_left h]

private theorem baseValue_ne_zero (n : ℕ) : baseValue n ≠ 0 := by
  unfold baseValue
  exact_mod_cast (Nat.zero_lt_succ 0).trans_le (le_max_right n 1) |>.ne'

/-- Mathematical meaning of a list of compressed powers. -/
def value (terms : List WeightedBase) : ℚ :=
  (terms.map fun t => baseValue t.1 ^ t.2).prod

private theorem value_append (a b : List WeightedBase) :
    value (a ++ b) = value a * value b := by
  simp [value]

/-- Add an exponent to the first term when their bases agree. -/
private def mergeHead (a : WeightedBase) : List WeightedBase → List WeightedBase
  | [] => [a]
  | b :: bs => if a.1 = b.1 then (a.1, a.2 + b.2) :: bs else a :: b :: bs

private theorem value_mergeHead (a : WeightedBase) (bs : List WeightedBase) :
    value (mergeHead a bs) = baseValue a.1 ^ a.2 * value bs := by
  cases bs with
  | nil => simp [mergeHead, value]
  | cons b bs =>
    by_cases h : a.1 = b.1
    · simp [mergeHead, value, h, zpow_add₀ (baseValue_ne_zero b.1), mul_assoc]
    · simp [mergeHead, value, h]

private theorem value_foldr (ts : List WeightedBase) : value (ts.foldr mergeHead []) = value ts := by
  induction ts with
  | nil => rfl
  | cons a as ih =>
    change value (mergeHead a (as.foldr mergeHead [])) = baseValue a.1 ^ a.2 * value as
    rw [value_mergeHead, ih]

private theorem value_partition (takeLeft : WeightedBase → Bool) (ts : List WeightedBase) :
    value (ts.filter takeLeft) * value (ts.filter (fun t => !takeLeft t)) = value ts := by
  induction ts with
  | nil => simp [value]
  | cons a as ih =>
    cases h : takeLeft a
    · simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, if_false, if_true]
      change value (as.filter takeLeft) *
        (baseValue a.1 ^ a.2 * value (as.filter (fun t => !takeLeft t))) =
        baseValue a.1 ^ a.2 * value as
      rw [← ih]
      ac_rfl
    · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      change (baseValue a.1 ^ a.2 * value (as.filter takeLeft)) *
        value (as.filter (fun t => !takeLeft t)) = baseValue a.1 ^ a.2 * value as
      rw [mul_assoc, ih]

/-- Partition by successive binary intervals before adding exponents in each bucket. -/
def combine : ℕ → ℕ → List WeightedBase → List WeightedBase
  | _, _, [] => []
  | 0, _, ts => ts.foldr mergeHead []
  | fuel + 1, lower, ts =>
    let mid := lower + 2 ^ fuel
    let takeLeft := fun t : WeightedBase => t.1 < mid
    combine fuel lower (ts.filter takeLeft) ++ combine fuel mid (ts.filter (fun t => !takeLeft t))

theorem value_combine (fuel lower : ℕ) (ts : List WeightedBase) :
    value (combine fuel lower ts) = value ts := by
  induction fuel generalizing lower ts with
  | zero =>
    cases ts with
    | nil => rfl
    | cons a as => exact value_foldr (a :: as)
  | succ fuel ih =>
    cases ts with
    | nil => rfl
    | cons a as => simp only [combine, value_append, ih, value_partition]

private theorem value_one_of_zero_exponents (ts : List WeightedBase)
    (h : ts.all (fun t => t.2 == 0) = true) : value ts = 1 := by
  induction ts with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [value, h.1, show (as.map (fun t => baseValue t.1 ^ t.2)).prod = 1 from ih h.2]

private theorem value_factors (ns : List ℕ) (e : ℤ) (hp : ∀ p ∈ ns, 0 < p) :
    value (ns.map fun p => (p, e)) = (ns.prod : ℚ) ^ e := by
  induction ns with
  | nil => simp [value]
  | cons n ns ih =>
    change baseValue n ^ e * value (ns.map fun p => (p, e)) = ((n * ns.prod : ℕ) : ℚ) ^ e
    rw [ih (fun p hm => hp p (List.mem_cons_of_mem _ hm)),
      baseValue_of_pos (hp n (by simp)), Nat.cast_mul, mul_zpow]

/-- Check that all supplied positive-factor lists multiply back to their bases. -/
def factorsValid : List WeightedBase → List (List ℕ) → Bool
  | [], [] => true
  | t :: ts, f :: fs => (f.prod == max t.1 1) && f.all (fun i => 0 < i) && factorsValid ts fs
  | _, _ => false

private def factorTerms : List WeightedBase → List (List ℕ) → List WeightedBase
  | t :: ts, f :: fs => f.map (fun p => (p, t.2)) ++ factorTerms ts fs
  | _, _ => []

private theorem value_factorTerms (ts : List WeightedBase) (fs : List (List ℕ))
    (h : factorsValid ts fs = true) : value (factorTerms ts fs) = value ts := by
  induction ts generalizing fs with
  | nil => cases fs <;> rfl
  | cons t ts ih =>
    cases fs with
    | nil => cases h
    | cons f fs =>
      simp only [factorsValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
      rw [factorTerms, value_append, value_factors _ _ h.1.2, h.1.1, ih fs h.2]
      rfl

/-- A check with supplied factor decompositions. No primality claim is needed. -/
def check (ts : List WeightedBase) (fs : List (List ℕ)) : Bool :=
  factorsValid ts fs && (combine 19 0 (factorTerms ts fs)).all (fun t => t.2 == 0)

theorem check_sound (ts : List WeightedBase) (fs : List (List ℕ)) (h : check ts fs = true) :
    value ts = 1 := by
  simp only [check, Bool.and_eq_true] at h
  have hh := value_one_of_zero_exponents _ h.2
  rwa [value_combine, value_factorTerms ts fs h.1] at hh

/-- Exactly the source range and divisibility condition, over natural indices. -/
def Allowed (d b : ℕ) : Prop := 0 < 2 * b ∧ 2 * b < d ∧ b % 3 ≠ 0

instance allowedDecidable (d b : ℕ) : Decidable (Allowed d b) := by
  unfold Allowed
  infer_instance

/-- Split the source's first rational ratio into its two signed powers. -/
def firstTerms (d : ℕ) (t : WeightedBase) : List WeightedBase :=
  [(d - t.1, t.2), (t.1, -t.2)]

/-- Split the source's second rational ratio into its four signed powers. -/
def secondTerms (d : ℕ) (t : WeightedBase) : List WeightedBase :=
  [(2 * d + t.1, t.2), (2 * d - t.1, t.2), (3 * d - t.1, -t.2), (d + t.1, -t.2)]

/-- The source's first ratio in rational arithmetic. -/
def ratioA (d b : ℕ) : ℚ := ((d : ℚ) - b) / b

/-- The source's second ratio in rational arithmetic. -/
def ratioR (d b : ℕ) : ℚ :=
  ((2 * (d : ℚ) + b) * (2 * (d : ℚ) - b)) / ((3 * (d : ℚ) - b) * (d + (b : ℚ)))

-- Positive ratios even outside the support, for the Finsupp transport.
private def safeA (d b : ℕ) : ℚ := baseValue (d - b) / baseValue b

private def safeR (d b : ℕ) : ℚ :=
  (baseValue (2 * d + b) * baseValue (2 * d - b)) /
    (baseValue (3 * d - b) * baseValue (d + b))

private theorem safeA_ne_zero (d b : ℕ) : safeA d b ≠ 0 :=
  div_ne_zero (baseValue_ne_zero _) (baseValue_ne_zero _)

private theorem safeR_ne_zero (d b : ℕ) : safeR d b ≠ 0 :=
  div_ne_zero (mul_ne_zero (baseValue_ne_zero _) (baseValue_ne_zero _))
    (mul_ne_zero (baseValue_ne_zero _) (baseValue_ne_zero _))

private theorem safeA_eq {d b : ℕ} (h : Allowed d b) : safeA d b = ratioA d b := by
  rcases h with ⟨hpos, hlt, _⟩
  rw [safeA, ratioA, baseValue_of_pos (by omega : 0 < d - b),
    baseValue_of_pos (by omega : 0 < b), Nat.cast_sub (by omega)]

private theorem safeR_eq {d b : ℕ} (h : Allowed d b) : safeR d b = ratioR d b := by
  rcases h with ⟨hpos, hlt, _⟩
  rw [safeR, ratioR, baseValue_of_pos (by omega : 0 < 2 * d + b),
    baseValue_of_pos (by omega : 0 < 2 * d - b), baseValue_of_pos (by omega : 0 < 3 * d - b),
    baseValue_of_pos (by omega : 0 < d + b), Nat.cast_sub (by omega : b ≤ 2 * d),
    Nat.cast_sub (by omega : b ≤ 3 * d)]
  push_cast
  rfl

private theorem value_firstTerms (d : ℕ) (t : WeightedBase) :
    value (firstTerms d t) = safeA d t.1 ^ t.2 := by
  rw [safeA, div_zpow]
  simp [firstTerms, value, zpow_neg, div_eq_mul_inv]

private theorem value_secondTerms (d : ℕ) (t : WeightedBase) :
    value (secondTerms d t) = safeR d t.1 ^ t.2 := by
  rw [safeR, div_zpow, mul_zpow, mul_zpow, div_eq_mul_inv, mul_inv_rev]
  simp only [secondTerms, value, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    zpow_neg, mul_one]
  ac_rfl

private theorem value_flatMap (terms : WeightedBase → List WeightedBase)
    (f : WeightedBase → ℚ) (hf : ∀ t, value (terms t) = f t) (rows : List WeightedBase) :
    value (rows.flatMap terms) = (rows.map f).prod := by
  induction rows with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons, value_append, List.map_cons, List.prod_cons, hf, ih]

private noncomputable def coefficients : List WeightedBase → ℕ →₀ ℤ
  | [] => 0
  | t :: ts => Finsupp.single t.1 t.2 + coefficients ts

private theorem coefficients_support (d : ℕ) (rows : List WeightedBase)
    (h : ∀ t ∈ rows, Allowed d t.1) :
    ∀ b ∈ (coefficients rows).support, Allowed d b := by
  induction rows with
  | nil => simp [coefficients]
  | cons a as ih =>
    intro b hb
    have munion := Finsupp.support_add hb
    rw [Finset.mem_union] at munion
    rcases munion with ha | ha
    · have he := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
      simpa only [he] using h a List.mem_cons_self
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) b ha

private theorem coefficients_sum (rows : List WeightedBase) :
    (coefficients rows).sum (fun _ e => e) = (rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp [coefficients]
  | cons a as ih =>
    simp [coefficients, Finsupp.sum_add_index', Finsupp.sum_single_index, ih]

private theorem coefficients_prod (rows : List WeightedBase) (f : ℕ → ℚ) (hf : ∀ b, f b ≠ 0) :
    (coefficients rows).prod (fun b e => f b ^ e) = (rows.map fun t => f t.1 ^ t.2).prod := by
  induction rows with
  | nil => simp [coefficients]
  | cons a as ih =>
    simp [coefficients, Finsupp.prod_add_index', Finsupp.prod_single_index, zpow_add₀ (hf _), ih]

/-- Convert the compressed checks to the exact sparse finite-product relation. -/
theorem relation_of_checks (d : ℕ) (rows : List WeightedBase)
    (valid : rows.all (fun t => decide (Allowed d t.1)) = true)
    (positive : 0 < (rows.map Prod.snd).sum)
    {aFactors rFactors : List (List ℕ)}
    (a : check (rows.flatMap (firstTerms d)) aFactors = true)
    (r : check (rows.flatMap (secondTerms d)) rFactors = true) :
    ∃ e : ℕ →₀ ℤ, (∀ b ∈ e.support, Allowed d b) ∧ 0 < e.sum (fun _ z => z) ∧
      e.prod (fun b z => ratioA d b ^ z) = 1 ∧ e.prod (fun b z => ratioR d b ^ z) = 1 := by
  have hs : ∀ b ∈ (coefficients rows).support, Allowed d b :=
    coefficients_support d rows (by simpa using valid)
  refine ⟨coefficients rows, hs, by simpa only [coefficients_sum] using positive, ?_, ?_⟩
  · calc
      _ = (coefficients rows).prod (fun b z => safeA d b ^ z) := by
        unfold Finsupp.prod
        apply Finset.prod_congr rfl
        intro b hb
        exact congrArg (· ^ coefficients rows b) (safeA_eq (hs b hb)).symm
      _ = (rows.map fun t => safeA d t.1 ^ t.2).prod :=
        coefficients_prod rows _ (safeA_ne_zero d)
      _ = value (rows.flatMap (firstTerms d)) :=
        (value_flatMap _ _ (value_firstTerms d) rows).symm
      _ = 1 := check_sound _ _ a
  · calc
      _ = (coefficients rows).prod (fun b z => safeR d b ^ z) := by
        unfold Finsupp.prod
        apply Finset.prod_congr rfl
        intro b hb
        exact congrArg (· ^ coefficients rows b) (safeR_eq (hs b hb)).symm
      _ = (rows.map fun t => safeR d t.1 ^ t.2).prod :=
        coefficients_prod rows _ (safeR_ne_zero d)
      _ = value (rows.flatMap (secondTerms d)) :=
        (value_flatMap _ _ (value_secondTerms d) rows).symm
      _ = 1 := check_sound _ _ r

end Family059
