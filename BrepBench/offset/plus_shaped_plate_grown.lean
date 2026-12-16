import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.plus_shaped_plate_grown

/-- A plus-shaped plate offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (extrude plus 0 2).grown 1

def volume (_ : Unit) : Val :=
  let t : Surd := 2
  let A : Surd := 45
  let P : Surd := 36
  let d : Surd := 1
  let k : Val := 2 * π - 4
  t * (A + P * d + k * d ^ 2) + 2 * (A * d + π * (P * d ^ 2) / 4 + 2 * (k * d ^ 3) / 3)

def area (_ : Unit) : Val :=
  let t : Surd := 2
  let P : Surd := 36
  let k : Val := 2 * π - 4
  let d : Surd := 1
  let A : Surd := 45
  t * (P + 2 * (k * d)) + 2 * (A + π * (P * d) / 2 + 2 * (k * d ^ 2))

end BrepBench.offset.plus_shaped_plate_grown
