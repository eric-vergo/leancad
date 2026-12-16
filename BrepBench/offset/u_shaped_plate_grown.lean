import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.u_shaped_plate_grown

/-- A U-shaped plate offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (extrude [(0, 0), (9, 0), (9, 9), (6, 9), (6, 3), (3, 3), (3, 9), (0, 9)] 0 2).grown 1

def volume (_ : Unit) : Val :=
  let t : Surd := 2
  let A : Surd := 63
  let P : Surd := 48
  let d : Surd := 1
  let k : Val := 3 * π / 2 - 2
  t * (A + P * d + k * d ^ 2) + 2 * (A * d + π * (P * d ^ 2) / 4 + 2 * (k * d ^ 3) / 3)

def area (_ : Unit) : Val :=
  let t : Surd := 2
  let P : Surd := 48
  let k : Val := 3 * π / 2 - 2
  let d : Surd := 1
  let A : Surd := 63
  t * (P + 2 * (k * d)) + 2 * (A + π * (P * d) / 2 + 2 * (k * d ^ 2))

end BrepBench.offset.u_shaped_plate_grown
