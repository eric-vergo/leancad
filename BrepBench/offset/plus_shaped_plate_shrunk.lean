import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.plus_shaped_plate_shrunk

/-- A plus-shaped plate offset inward by 1. -/
def solid (_ : Unit) : Res Solid := (extrude plus 0 4).shrunk 1

def volume (_ : Unit) : Val :=
  let t : Surd := 4
  let d : Surd := 1
  let A : Surd := 45
  let P : Surd := 36
  (t - 2 * d) * (A - P * d + (8 - π) * d ^ 2)

def area (_ : Unit) : Val :=
  let A : Surd := 45
  let P : Surd := 36
  let d : Surd := 1
  let t : Surd := 4
  2 * (A - P * d + (8 - π) * d ^ 2) + (t - 2 * d) * (P - 16 * d + 2 * π * d)

end BrepBench.offset.plus_shaped_plate_shrunk
