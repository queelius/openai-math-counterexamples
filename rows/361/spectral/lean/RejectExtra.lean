/- SPDX-License-Identifier: Apache-2.0 -/
import Prefix

open Family361

-- At the first partial degree, one more selected vector violates strictness.
example : selectionWeight 49980 24853 1620867217627680990607263100832962396912209191170505 <
    threshold * selectionCount 49980 24853 1620867217627680990607263100832962396912209191170505 := by
  decide +kernel
