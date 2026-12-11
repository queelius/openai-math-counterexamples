import Stabilization

open Family047Port

-- The reversed shift does not send the source relation to zero.
example :
    ((fromLinear (1 : ℤ) 0 0 2 0).shift 2).H = 0 := by
  norm_num [Point.H, Point.x, Point.shift, Point.cubeStep, fromLinear]
