import Kummer
import Chern

open scoped BigOperators

theorem solution :
    let edges : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    let incident := fun (e : Fin 6) (v : Fin 4) => (edges e).1 == v || (edges e).2 == v
    let meets := fun (p q : Fin 6 ⊕ Fin 4) =>
      match p, q with
      | .inl e, .inl f => !(incident e (edges f).1 || incident e (edges f).2)
      | .inl e, .inr v => incident e v
      | .inr v, .inl e => incident e v
      | .inr _, .inr _ => false
    let order : (Fin 6 ⊕ Fin 4) → Fin 6 → ℤ := fun p f =>
      match p, f with
      | .inl e, f => if e = f then 1 else 0
      | .inr v, f => if incident f v then 1 else 0
    let val := fun d p i => order p i - order p d
    (∀ d p q, meets p q = true →
      (∃ i j : Fin 6, i ≠ d ∧ j ≠ d ∧
        let det := val d p i * val d q j - val d p j * val d q i
        det = 1 ∨ det = -1) ∧
      ∀ (R : Type) [CommRing R] (a b : R),
        (∀ i : Fin 6, a * (val d p i : R) + b * (val d q i : R) = 0) → a = 0 ∧ b = 0) ∧
    (∀ n : ℚ, 0 < n →
      let d := n ^ 5
      let k2 := 5 * d * (1 - 2 / n) ^ 2
      let c2 := d * (2 - 10 / n + 15 / n ^ 2)
      let h2 := 5 * d / n ^ 2
      k2 - 2 * c2 = n ^ 3 * (n ^ 2 - 10) ∧
      k2 - 2 * c2 - 6 * h2 = n ^ 3 * (n ^ 2 - 40) ∧
      3 * c2 - k2 = n ^ 3 * (n - 5) ^ 2) ∧
    (∀ n : ℕ, 0 < n → (0 < (n : ℚ) ^ 3 * ((n : ℚ) ^ 2 - 40) ↔ 7 ≤ n)) := by
  exact ⟨fun d p q h => ⟨Family195.node_has_unit_minor d p q h,
    fun R _ a b hab => Family195.node_independence d p q h R a b hab⟩,
    Family195.chern_differences, Family195.obstruction_threshold⟩
