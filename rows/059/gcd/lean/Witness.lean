import RelationData

namespace Family059

-- The kernel checks the exact data and the two exponent cancellations separately.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem witness_valid : witness.all (fun t => decide (Allowed (3 ^ 11) t.1)) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem witness_positive : 0 < (witness.map Prod.snd).sum := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem witness_A : check (witness.flatMap (firstTerms (3 ^ 11))) aFactors = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem witness_R : check (witness.flatMap (secondTerms (3 ^ 11))) rFactors = true := by
  decide +kernel

/-- The finite-product lemma, with zero coefficients omitted from the sums and products. -/
theorem seed_product :
    let d : ℕ := 3 ^ 11
    ∃ e : ℕ →₀ ℤ, (∀ b ∈ e.support, 0 < 2 * b ∧ 2 * b < d ∧ b % 3 ≠ 0) ∧
      0 < e.sum (fun _ z => z) ∧
      e.prod (fun b z => (((d : ℚ) - b) / b) ^ z) = 1 ∧
      e.prod (fun b z =>
        (((2 * (d : ℚ) + b) * (2 * (d : ℚ) - b)) /
          ((3 * (d : ℚ) - b) * (d + (b : ℚ)))) ^ z) = 1 :=
  relation_of_checks (3 ^ 11) witness witness_valid witness_positive witness_A witness_R

#print axioms Family059.seed_product

end Family059
