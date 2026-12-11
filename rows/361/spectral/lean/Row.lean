/- SPDX-License-Identifier: Apache-2.0 -/
import Prefix

namespace Family361

structure Row where
  degree : ℕ
  groups : ℕ
  take : ℕ
  count : ℕ
  weighted : ℕ
  slack : ℕ

/-- All certificate fields are checked against the exact rational model. -/
def Row.Valid (r : Row) : Prop :=
  r.groups ≤ r.degree/2+1 ∧
    (r.groups = r.degree/2+1 → r.take=0) ∧
    (r.groups ≤ r.degree/2 →
      (r.take:ℚ) < paired r.degree r.groups ∧
        threshold*(r.count+1) ≤ r.weighted+eigenNumerator r.degree r.groups) ∧
    0 < r.count ∧
    (r.count:ℚ) = selectionCount r.degree r.groups r.take ∧
    (r.weighted:ℚ) = selectionWeight r.degree r.groups r.take ∧
    0 < r.slack ∧
    (r.slack:ℚ) = threshold*r.count-r.weighted

instance (r : Row) : Decidable r.Valid := by
  unfold Row.Valid
  infer_instance

theorem Row.literal_count {r : Row} (h : r.Valid) :
    (r.count:ℚ) =
      (∑ b ∈ Finset.range r.groups, paired r.degree b) + r.take := by
  rw [h.2.2.2.2.1, selectionCount, prefixCount_eq_sum h.1]

theorem Row.literal_mean {r : Row} (h : r.Valid) :
    (∑ b ∈ Finset.range r.groups, paired r.degree b * eigenNumerator r.degree b) +
        r.take * eigenNumerator r.degree r.groups <
      threshold * (r.count:ℚ) := by
  have hw := h.2.2.2.2.2.1
  rw [selectionWeight, prefixWeight_eq_sum h.1] at hw
  rw [← hw]
  have hs : (0:ℚ) < (r.slack:ℚ) := by exact_mod_cast h.2.2.2.2.2.2.1
  rw [h.2.2.2.2.2.2.2] at hs
  linarith

def ValidRows (rows : List Row) : Prop := ∀ row ∈ rows, row.Valid

lemma valid_of_check {rows : List Row} (h : rows.all (fun r => decide r.Valid) = true) :
    ValidRows rows := by
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

lemma append_valid {left right : List Row} (hl : ValidRows left) (hr : ValidRows right) :
    ValidRows (left ++ right) := by
  intro row belongs
  rcases List.mem_append.mp belongs with h | h
  · exact hl row h
  · exact hr row h

end Family361
