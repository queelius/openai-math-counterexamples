import Mathlib

set_option autoImplicit false

namespace Family050

abbrev Bidegree := ℤ × ℤ

def leftLine (m : ℤ) : Bidegree := (24 * m, 0)
def rightLine (m : ℤ) : Bidegree := (0, 24 * m)
def divisor (m : ℤ) : Bidegree := (3 * m, 3 * m)
def leftKernel (m : ℤ) : Bidegree := leftLine m - divisor m
def rightKernel (m : ℤ) : Bidegree := rightLine m - divisor m
def kernelProduct (m : ℤ) : Bidegree := leftKernel m + rightKernel m

/-- Each step records both line quotients and adds the two kernel degrees. -/
def alternatingFactors (m : ℤ) : ℕ → Bidegree → List Bidegree
  | 0, twist => [twist]
  | r + 1, twist =>
      (twist + (2 * (r + 1) : ℕ) • rightLine m) ::
      (twist + leftKernel m + (2 * (r + 1) - 1 : ℕ) • leftLine m) ::
      alternatingFactors m r (twist + kernelProduct m)

def twistDegree (p : ℕ) : Bidegree := (2 * (p : ℤ) - 1, 2 * (p : ℤ) - 1)

def firstFactor (m : ℤ) (p j : ℕ) : Bidegree :=
  let n := 2 * (p : ℤ)
  (18 * m * j + n - 1, 18 * m * j + 24 * m * (n - 2 * j) + n - 1)

def secondFactor (m : ℤ) (p j : ℕ) : Bidegree :=
  let n := 2 * (p : ℤ)
  (18 * m * j + 24 * m * (n - 2 * j) - 3 * m + n - 1,
   18 * m * j - 3 * m + n - 1)

def terminalFactor (m : ℤ) (p : ℕ) : Bidegree :=
  let n := 2 * (p : ℤ)
  (9 * m * n + n - 1, 9 * m * n + n - 1)

def printedFactors (m : ℤ) (p : ℕ) : List Bidegree :=
  ((List.range' 0 p).flatMap fun j => [firstFactor m p j, secondFactor m p j]) ++
    [terminalFactor m p]

theorem kernel_bidegrees (m : ℤ) :
    leftKernel m = (21 * m, -3 * m) ∧ rightKernel m = (-3 * m, 21 * m) ∧
    kernelProduct m = (18 * m, 18 * m) := by
  constructor
  · simp [leftKernel, leftLine, divisor, Prod.sub_def]
    ring_nf
  constructor
  · simp [rightKernel, rightLine, divisor, Prod.sub_def]
    ring_nf
  · simp [kernelProduct, leftKernel, rightKernel, leftLine, rightLine, divisor,
      Prod.sub_def, Prod.add_def]
    ring_nf
    simp

private theorem shiftedFactors (m : ℤ) (p r j : ℕ) (hp : p = j + r) :
    alternatingFactors m r (twistDegree p + j • kernelProduct m) =
      ((List.range' j r).flatMap fun q => [firstFactor m p q, secondFactor m p q]) ++
        [terminalFactor m p] := by
  induction r generalizing j with
  | zero =>
      have h : p = j := by omega
      subst j
      simp [alternatingFactors, twistDegree, terminalFactor, (kernel_bidegrees m).2.2,
        Prod.add_def]
      ring_nf
  | succ r ih =>
      have hn : (((2 * (r + 1) - 1 : ℕ) : ℤ)) = 2 * (r : ℤ) + 1 := by omega
      have hnext : p = (j + 1) + r := by omega
      rw [List.range'_succ, List.flatMap_cons]
      simp only [alternatingFactors, List.cons_append, List.nil_append, List.cons.injEq]
      refine ⟨?_, ?_, ?_⟩
      · simp [firstFactor, rightLine, twistDegree, (kernel_bidegrees m).2.2,
          Prod.add_def]
        have hj : (p : ℤ) = (j : ℤ) + r + 1 := by omega
        rw [hj]
        ring_nf
        simp
      · simp [secondFactor, leftLine, twistDegree, (kernel_bidegrees m).1,
          (kernel_bidegrees m).2.2, Prod.add_def, hn]
        have hj : (p : ℤ) = (j : ℤ) + r + 1 := by omega
        rw [hj]
        ring_nf
        simp
      · rw [show twistDegree p + j • kernelProduct m + kernelProduct m =
            twistDegree p + (j + 1) • kernelProduct m by rw [succ_nsmul, add_assoc]]
        exact ih (j + 1) hnext

theorem alternating_eq_printed (m : ℤ) (p : ℕ) :
    alternatingFactors m p (twistDegree p) = printedFactors m p := by
  simpa [printedFactors] using shiftedFactors m p p 0 (by simp)

theorem alternating_length (m : ℤ) (p : ℕ) (twist : Bidegree) :
    (alternatingFactors m p twist).length = 2 * p + 1 := by
  induction p generalizing twist with
  | zero => simp [alternatingFactors]
  | succ r ih =>
      simp only [alternatingFactors, List.length_cons, ih]
      omega

/-- Summing the degrees gives the symmetric-power total plus the common twist. -/
theorem alternating_sum (m : ℤ) (p : ℕ) (twist : Bidegree) :
    (alternatingFactors m p twist).sum =
      (2 * p + 1 : ℕ) • twist +
      (21 * m * p * (2 * p + 1), 21 * m * p * (2 * p + 1)) := by
  induction p generalizing twist with
  | zero => simp [alternatingFactors]
  | succ r ih =>
      rcases twist with ⟨x, y⟩
      have h : (((2 * (r + 1) - 1 : ℕ) : ℤ)) = 2 * (r : ℤ) + 1 := by omega
      simp [alternatingFactors, ih, (kernel_bidegrees m).1,
        (kernel_bidegrees m).2.2, leftLine, rightLine, Prod.add_def, h]
      ring_nf
      simp

theorem printed_sum (m : ℤ) (p : ℕ) :
    (printedFactors m p).sum =
      (21 * m * p * (2 * p + 1) + (2 * p + 1) * (2 * p - 1),
       21 * m * p * (2 * p + 1) + (2 * p + 1) * (2 * p - 1)) := by
  rw [← alternating_eq_printed, alternating_sum]
  simp [twistDegree, Prod.add_def]
  ring_nf

def nonnegative (x : Bidegree) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2

/-- The range is sharp for the displayed line degrees. -/
theorem exact_bidegree_range (m : ℤ) (p : ℕ) (hm : 1 ≤ m) (hp : 0 < p) :
    (∀ d ∈ printedFactors m p, nonnegative d) ↔ 3 * m ≤ 2 * (p : ℤ) - 1 := by
  constructor
  · intro h
    have mem : secondFactor m p 0 ∈ printedFactors m p := by
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨0, by simpa using hp, by simp⟩
    have bound := (h _ mem).2
    simp [secondFactor] at bound
    omega
  · intro h d hd
    have hm0 : 0 ≤ m := by omega
    have hn : 0 ≤ 2 * (p : ℤ) - 1 := by omega
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨j, hj, hd⟩ := List.mem_flatMap.mp hd
      have hjp : j < p := by simpa using hj
      have hj0 : (0 : ℤ) ≤ j := by omega
      have hjn : 0 ≤ 2 * (p : ℤ) - 2 * j := by omega
      have hbase : 0 ≤ 18 * m * (j : ℤ) := by positivity
      have hextra : 0 ≤ 24 * m * (2 * (p : ℤ) - 2 * j) := by positivity
      rcases List.mem_cons.mp hd with rfl | hd
      · unfold nonnegative firstFactor
        exact ⟨by linarith, by linarith⟩
      · obtain rfl : d = secondFactor m p j := by simpa using hd
        unfold nonnegative secondFactor
        exact ⟨by linarith, by linarith⟩
    · obtain rfl : d = terminalFactor m p := by simpa using hd
      unfold nonnegative terminalFactor
      have ht : 0 ≤ 9 * m * (2 * (p : ℤ)) := by positivity
      exact ⟨by linarith, by linarith⟩

end Family050
