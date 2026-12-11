import Target

-- The stationary-point threshold fails if it is lowered from 9 to 8.
example : ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ 0 < d ∧ Family353.Stationary 8 a b d :=
  (Family353.positive_stationary_iff 9 (by norm_num)).2 (by norm_num)
