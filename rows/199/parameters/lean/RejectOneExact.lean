import Controls

open Family199

-- False control for a specialization that fails already at the augmentation.
example : exactAt (1 : ZMod 2) 0 := by
  have impossible := one_fails_at_augmentation
  contradiction
