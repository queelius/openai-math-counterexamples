/- SPDX-License-Identifier: MIT -/
import Residues

open Family053

-- At chi = 3 the residue at infinity is minus one.
example : residueInfinity 3 = 0 := by
  rw [residueInfinity_small.2.2]
  norm_num
