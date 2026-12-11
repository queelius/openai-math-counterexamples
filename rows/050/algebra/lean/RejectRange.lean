import Port

open Family050

-- For m = 2 and n = 6, relaxing n - 1 ≥ 3m to n ≥ 3m fails.
example : ∀ d ∈ printedFactors 2 3, nonnegative d := by
  rw [exact_bidegree_range 2 3 (by decide) (by decide)]
  decide
