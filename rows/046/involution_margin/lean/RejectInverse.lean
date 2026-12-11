import Port

open Family046

example : checkBasisInverse (complementColumns xi eta (sigma 1 0)) (fun _ => 0) = true := by
  decide
