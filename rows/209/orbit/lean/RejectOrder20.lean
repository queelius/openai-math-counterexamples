import Orbit

-- The false order would require a proof of 40 ∣ 20.
example {G : Type*} [AddMonoid G] (Q : G) (h : addOrderOf Q = 40) :
    (20 : ℕ) • Q = 0 := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  rw [h]
  decide
