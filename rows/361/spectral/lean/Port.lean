/- SPDX-License-Identifier: Apache-2.0 -/
import Data

namespace Family361

open scoped BigOperators
open Prefix

private def sourceMultiplicity (l b : ℕ) : ℚ :=
  ((b+7).choose 7:ℚ)*((l-b+7).choose 7:ℚ) -
    ((b+6).choose 7:ℚ)*((l-b+6).choose 7:ℚ)

private def sourcePaired (l b : ℕ) : ℚ :=
  if 2*b=l then sourceMultiplicity l b else 2*sourceMultiplicity l b

private def sourceDimension (l : ℕ) : ℚ :=
  ((l+15).choose 15:ℚ) - ((l+13).choose 15:ℚ)

private def sourceTotal (l : ℕ) : ℚ :=
  ((l+15).choose 15:ℚ) + ((l+14).choose 15:ℚ)

private lemma sourceMultiplicity_eq {l b : ℕ} (hb : b ≤ l) :
    sourceMultiplicity l b = multiplicity l b :=
  (multiplicity_literal hb).symm

private lemma sourcePaired_eq {l b : ℕ} (hb : b ≤ l) :
    sourcePaired l b = paired l b := by
  simp only [sourcePaired, paired, sourceMultiplicity_eq hb]

private lemma sourceDimension_eq (l : ℕ) : sourceDimension l = dimension l := by
  simp only [sourceDimension, dimension, ← binomRat_nat, Nat.cast_add, Nat.cast_ofNat]

private lemma sourceTotal_eq (l : ℕ) : sourceTotal l = totalThrough l := by
  simp only [sourceTotal, totalThrough, ← binomRat_nat, Nat.cast_add, Nat.cast_ofNat]

private lemma sourcePrefix_eq {l groups : ℕ} (hg : groups ≤ l/2+1)
    (f : ℕ → ℚ) :
    (∑ b ∈ Finset.range groups, sourcePaired l b * f b) =
    ∑ b ∈ Finset.range groups, paired l b * f b := by
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [sourcePaired_eq (by omega : i ≤ l)]

private lemma sourcePrefix_count_eq {l groups : ℕ} (hg : groups ≤ l/2+1) :
    (∑ b ∈ Finset.range groups, sourcePaired l b) =
    ∑ b ∈ Finset.range groups, paired l b := by
  simpa only [mul_one] using sourcePrefix_eq hg (fun _ => 1)

private lemma sourceFull_mean {l : ℕ} (hl : l ≤ 49963) :
    (∑ b ∈ Finset.range (l+1), sourceMultiplicity l b * eigenNumerator l b) <
      threshold * sourceDimension l := by
  rw [sourceDimension_eq]
  convert full_degree_mean hl using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [sourceMultiplicity_eq (Finset.mem_range_succ_iff.mp hi)]

private def selectionRows : List (ℕ × ℕ × ℕ × ℕ) :=
  sourceRows.map fun r => (r.degree,r.groups,r.take,r.count)

set_option maxRecDepth 32768 in
private lemma selected_degrees :
    selectionRows.map (fun r => r.1) = List.range' 49964 249 := by
  decide +kernel

set_option maxRecDepth 32768 in
private lemma selected_high_total :
    (selectionRows.map (fun r => r.2.2.2)).sum =
      522325125014612524596700638648490137482778315854150326442 := by
  decide +kernel

private lemma total_selected :
    (∑ l ∈ Finset.Ico 2 49964, sourceDimension l) +
      (((selectionRows.map (fun r => r.2.2.2)).sum : ℕ) : ℚ) =
      46785537904676899645365728857267392956181699200186010789105 := by
  simp only [sourceDimension_eq]
  rw [low_total, selected_high_total]
  norm_num [totalThrough,binomRat]

private lemma total_comparator :
    sourceTotal 50000 = 46779709349146362239266126538609505511855492134986686636251 := by
  rw [sourceTotal_eq]
  norm_num [totalThrough,binomRat]

private lemma summary_counts :
    let total := (∑ l ∈ Finset.Ico 2 49964, sourceDimension l) +
      (((selectionRows.map (fun r => r.2.2.2)).sum : ℕ) : ℚ)
    total = 46785537904676899645365728857267392956181699200186010789105 ∧
      total-sourceTotal 50000 = 5828555530537406099602318657887444326207065199324152854 ∧
      sourceTotal 50000 < total := by
  dsimp only
  rw [total_selected, total_comparator]
  norm_num

/-- The partial-group certificate with the binomial multiplicity and eigenvalue formulas in the conclusion. -/
theorem family361_partial_group_spectral_selection :
    let μ (l b : ℕ) : ℚ :=
      ((b+7).choose 7:ℚ)*((l-b+7).choose 7:ℚ) -
        ((b+6).choose 7:ℚ)*((l-b+6).choose 7:ℚ)
    let paired (l b : ℕ) : ℚ := if 2*b=l then μ l b else 2*μ l b
    let num (l b : ℕ) : ℚ := 100000*(101*(l:ℚ)*(l+14)-((l:ℚ)-2*b)^2)
    let threshold : ℚ := 101*99853*50000*(50000+14)
    let dim (l : ℕ) : ℚ := ((l+15).choose 15:ℚ) - ((l+13).choose 15:ℚ)
    (∀ l, 2 ≤ l → l ≤ 49963 →
      0 < dim l ∧
      (∑ b ∈ Finset.range (l+1), μ l b * num l b) < threshold * dim l) ∧
    ∃ rows : List (ℕ × ℕ × ℕ × ℕ),
      rows.map (fun r => r.1) = List.range' 49964 249 ∧
      (∀ r ∈ rows,
        let l := r.1
        let groups := r.2.1
        let take := r.2.2.1
        let count := r.2.2.2
        let weight := (∑ b ∈ Finset.range groups, paired l b * num l b) + take * num l groups
        groups ≤ l/2+1 ∧
          (groups = l/2+1 → take = 0) ∧
          (groups ≤ l/2 → (take:ℚ) < paired l groups ∧
            threshold*(count+1) ≤ weight + num l groups) ∧
          0 < count ∧
          (count:ℚ) = (∑ b ∈ Finset.range groups, paired l b) + take ∧
          weight < threshold * (count:ℚ)) ∧
      let total := (∑ l ∈ Finset.Ico 2 49964, dim l) +
        (((rows.map (fun r => r.2.2.2)).sum : ℕ) : ℚ)
      let comparator : ℚ := ((50000+15).choose 15:ℚ) + ((50000+14).choose 15:ℚ)
      total = 46785537904676899645365728857267392956181699200186010789105 ∧
        total-comparator = 5828555530537406099602318657887444326207065199324152854 ∧
        comparator < total := by
  constructor
  · intro l _ hl
    change 0 < sourceDimension l ∧ _
    exact ⟨by rw [sourceDimension_eq]; exact dimension_pos l, sourceFull_mean hl⟩
  refine ⟨selectionRows, selected_degrees, ?_, ?_⟩
  · intro row member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    have hv := all_source_rows r hr
    have hweight :
        (∑ b ∈ Finset.range r.groups, sourcePaired r.degree b * eigenNumerator r.degree b) +
            r.take * eigenNumerator r.degree r.groups = (r.weighted:ℚ) := by
      rw [sourcePrefix_eq hv.1, ← prefixWeight_eq_sum hv.1]
      exact hv.2.2.2.2.2.1.symm
    change r.groups ≤ r.degree/2+1 ∧
      (r.groups = r.degree/2+1 → r.take = 0) ∧
      (r.groups ≤ r.degree/2 → (r.take:ℚ) < sourcePaired r.degree r.groups ∧
        threshold * (r.count+1) ≤
          (∑ b ∈ Finset.range r.groups, sourcePaired r.degree b * eigenNumerator r.degree b) +
            r.take * eigenNumerator r.degree r.groups + eigenNumerator r.degree r.groups) ∧
      0 < r.count ∧
      (r.count:ℚ) = (∑ b ∈ Finset.range r.groups, sourcePaired r.degree b) + r.take ∧
      (∑ b ∈ Finset.range r.groups, sourcePaired r.degree b * eigenNumerator r.degree b) +
          r.take * eigenNumerator r.degree r.groups < threshold * (r.count:ℚ)
    refine ⟨hv.1, hv.2.1, ?_, hv.2.2.2.1, ?_, ?_⟩
    · intro hpartial
      rw [sourcePaired_eq (by omega : r.groups ≤ r.degree), hweight]
      exact hv.2.2.1 hpartial
    · rw [sourcePrefix_count_eq hv.1]
      exact Row.literal_count hv
    · rw [sourcePrefix_eq hv.1]
      exact Row.literal_mean hv
  · exact summary_counts

#print axioms family361_partial_group_spectral_selection
#print axioms weighted_mean

end Family361
