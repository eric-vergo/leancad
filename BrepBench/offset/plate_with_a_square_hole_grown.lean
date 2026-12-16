import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.plate_with_a_square_hole_grown

/-- A plate with a square hole, offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (block o (vec 10 10 2) \ block (vec 3 3 (-1)) (vec 7 7 3)).grown 1

def volume (_ : Unit) : Val :=
  let t : Surd := 2
  let A : Surd := 10 ^ 2 - 4 ^ 2
  let P : Surd := 4 * 10 + 4 * 4
  let d : Surd := 1
  let k : Val := π - 4
  t * (A + P * d + k * d ^ 2) + 2 * (A * d + π * (P * d ^ 2) / 4 + 2 * (k * d ^ 3) / 3)

def area (_ : Unit) : Val :=
  let t : Surd := 2
  let P : Surd := 4 * 10 + 4 * 4
  let k : Val := π - 4
  let d : Surd := 1
  let A : Surd := 10 ^ 2 - 4 ^ 2
  t * (P + 2 * (k * d)) + 2 * (A + π * (P * d) / 2 + 2 * (k * d ^ 2))

end BrepBench.offset.plate_with_a_square_hole_grown
