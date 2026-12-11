import Orbit

#print axioms Family209.explicit_orbit

example {G : Type*} [AddMonoid G] (Q : G) (h : addOrderOf Q = 40) :
    (40 : ℕ) • Q = 0 ∧ (20 : ℕ) • Q ≠ 0 ∧ (8 : ℕ) • Q ≠ 0 := by
  constructor
  · rw [← h]
    exact addOrderOf_nsmul_eq_zero Q
  constructor <;> intro hz
  · have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [h] at hd
    exact (by decide : ¬ 40 ∣ 20) hd
  · have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [h] at hd
    exact (by decide : ¬ 40 ∣ 8) hd
