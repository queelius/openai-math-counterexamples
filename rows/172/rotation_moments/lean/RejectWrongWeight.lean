import Controls

-- The central weight -1 cannot replace -2 in the zeroth-moment claim.
example : Family172Controls.wrongWeightMoment = 0 := by
  rw [Family172Controls.wrongWeightMoment_eq_one]
  norm_num
