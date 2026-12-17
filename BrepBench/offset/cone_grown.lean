import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.cone_grown

/-- A cone offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (frustum o (vec 0 0 4) 3 0).grown 1

def volume (_ : Unit) : Val :=
  let R : Surd := 3
  let H : Surd := 4
  let L : Surd := 5
  let d : Surd := 1
  let β : Val := acos (1 / √(1 + (4 / 3) ^ 2))
  π * R ^ 2 * H / 3 + π * (R ^ 2 + R * L) * d + π * (H + R * (π - β)) * d ^ 2 + 4 * π * d ^ 3 / 3

def area (_ : Unit) : Val :=
  let R : Surd := 3
  let L : Surd := 5
  let H : Surd := 4
  let β : Val := acos (1 / √(1 + (4 / 3) ^ 2))
  let d : Surd := 1
  π * (R ^ 2 + R * L) + 2 * π * (H + R * (π - β)) * d + 4 * π * d ^ 2

end BrepBench.offset.cone_grown
