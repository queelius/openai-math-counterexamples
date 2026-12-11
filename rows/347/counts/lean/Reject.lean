import Target

-- Taking the maximum of totals in place of the total of degreewise maxima is false.
example : Family347.numberOfGenerators 1 Family347.Mtwo Family347.Mthree =
    max Family347.Mtwo.sum Family347.Mthree.sum := by decide
