/- SPDX-License-Identifier: MIT -/
import Port

open Family053

example : residueInfinity 1 = -324 ∧ residueInfinity 2 = -48 ∧ residueInfinity 3 = -1 :=
  residueInfinity_small

example : residueInfinity 4 = 0 :=
  (residueInfinity_cutoff (chi := 4) (by decide)).2 (by decide)

example : scalar 1 < 0 ∧ scalar 2 < 0 ∧ scalar 3 < 0 ∧ scalar 4 < 0 :=
  ⟨scalar_negative _ (by decide), scalar_negative _ (by decide),
    scalar_negative _ (by decide), scalar_negative _ (by decide)⟩
