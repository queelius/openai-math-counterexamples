import Classification

open Family199

-- Zero does give an exact seed complex even in the smallest field.
example (n : ℕ) : exactAt (0 : ZMod 2) n := zero_exact n

theorem one_fails_at_augmentation : ¬ exactAt (1 : ZMod 2) 0 := by
  change ¬ Function.Exact (rightU (1 : ZMod 2)) augmentation
  rw [exact_augmentation]
  exact not_not_intro rfl

-- Conditional on order three, degrees zero and one are exact and degree two fails.
example {K : Type*} [Field K] [CharP K 2] (q : K) (hq : orderOf q = 3) :
    exactAt q 0 ∧ exactAt q 1 ∧ ¬ exactAt q 2 := by
  have result := first_failure q (by simp [hq])
  rw [hq] at result
  exact ⟨result.2 0 (by decide), result.2 1 (by decide), result.1⟩

-- At q=0, the generic one-dimensional degree-two dual profile fails.
example :
    Module.finrank (ZMod 2)
      (zeroDualCycles (ZMod 2) 0 ⧸ LinearMap.range (zeroDualIncoming (K := ZMod 2) 0)) = 2 :=
  zero_dual_dimension 0

#print axioms Family199.parameter_classification
#print axioms Family199.higher_residual
#print axioms Family199.higher_dual_residual
#print axioms Family199.zero_dual_dimension
