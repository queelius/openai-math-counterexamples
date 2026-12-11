import Controls

open Family059

-- Raising 6 to the second power does not preserve cancellation.
example : check [(6, 2), (2, -1), (3, -1)] [[2, 3], [2], [3]] = true := by
  rw [changedExponent]
  decide
