import Port

open Family046

example : monodromyMajorant (49 / 200) 578 < 1 / 100 := by
  rw [exact_majorant_cutoff]
  decide
