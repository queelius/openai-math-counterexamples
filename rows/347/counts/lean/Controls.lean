import Target

open Family347

#print axioms solution

example : numberOfGenerators 1 Mtwo Mthree = 140 := by decide

-- Taking the maximum after summing loses the early degrees dominated by 2-torsion.
example : max Mtwo.sum Mthree.sum = 128 := by decide
example : numberOfGenerators 1 Mtwo Mthree ≠ max Mtwo.sum Mthree.sum := by decide
example : deficit 0 = 1 / 128 := by norm_num [deficit]
