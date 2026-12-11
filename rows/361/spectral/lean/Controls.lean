/- SPDX-License-Identifier: Apache-2.0 -/
import Port

namespace Family361

open Prefix

-- Zero selected groups and one copy of the even middle group.
example : prefixCount 10 0 = 0 := by decide +kernel
example : paired 10 5 = multiplicity 10 5 := by decide +kernel

-- The count and weight of a small complete prefix can be checked literally.
example : prefixWeight 14 3 =
    paired 14 0 * eigenNumerator 14 0 +
      paired 14 1 * eigenNumerator 14 1 + paired 14 2 * eigenNumerator 14 2 := by
  rw [prefixWeight_eq_sum (by decide : 3 ≤ 14/2+1)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

-- The concrete closed-form comparison rejects one more vector.
theorem first_extra_fails :
    threshold * selectionCount 49980 24853 1620867217627680990607263100832962396912209191170505 ≤
    selectionWeight 49980 24853 1620867217627680990607263100832962396912209191170505 := by
  decide +kernel

example : threshold ≤ eigenNumerator 50213 0 := by decide +kernel

end Family361
