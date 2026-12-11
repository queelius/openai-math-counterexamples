/- SPDX-License-Identifier: Apache-2.0 -/
import Integral

open MvPolynomial Family049.AbhyankarSathaye

-- The integral critical value is -1, so this altered claim must fail.
example : eval (criticalPoint (K := ℤ)) F = 1 := by
  rw [eval_F]
  norm_num
