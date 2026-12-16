import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.drilled_plate_grown

/-- A drilled plate offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (drilled 10 4 3).grown 1

def volume (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 20
  let c : Surd := 4
  let d : Surd := 1
  let V₀ : Val := a * b * c + 2 * (a * b + b * c + c * a) * d + π * (a + b + c) * d ^ 2 + 4 * π * d ^ 3 / 3
  let r : Surd := 3
  V₀ - π * (r - d) ^ 2 * c - 2 * π * (r ^ 2 * d - π * (r * d ^ 2) / 2 + 2 * d ^ 3 / 3)

def area (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 20
  let c : Surd := 4
  let d : Surd := 1
  let A₀ : Val := 2 * (a * b + b * c + c * a) + 2 * π * (a + b + c) * d + 4 * π * d ^ 2
  let r : Surd := 3
  A₀ - 2 * π * r ^ 2 + 2 * π * (r - d) * c + 2 * 2 * π * (π * (r * d) / 2 - d ^ 2)

end BrepBench.offset.drilled_plate_grown
