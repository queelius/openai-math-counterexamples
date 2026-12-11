import Target

-- The endpoint arithmetic witnesses q = 48, so a cutoff at 49 is false for these inequalities.
example : 49 ≤ (48 : ℕ) :=
  (Family162.arithmetic_floor 48 (1 / 4) (by norm_num) (by norm_num)).1
