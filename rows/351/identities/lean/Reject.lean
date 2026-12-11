import Target

-- Lowering the exponent cutoff by one claims a false bound at q = 11.
example : Family351.radialExponent 11 < 5 / 2 :=
  (Family351.exponent_window 12 (by decide)).2.2 (by decide)
