import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.recessed_plate_grown_past_its_recess

/-- A plate with a shallow round recess, offset outward past the recess's radius. -/
def solid (_ : Unit) : Res Solid := (block (vec (-10) (-10) 0) (vec 10 10 4) \ drill 0 0 3 3 5).grown 4

def volume (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 20
  let c : Surd := 4
  let d : Surd := 4
  let V₀ : Val := a * b * c + 2 * (a * b + b * c + c * a) * d + π * (a + b + c) * d ^ 2 + 4 * π * d ^ 3 / 3
  V₀ - 2 * π * ((3 - √7) ^ 2 / 2 + 15 * √7 / 2 - 24 * acos √(1 - (√7 / 4) ^ 2) - 5 / 3)

def area (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 20
  let c : Surd := 4
  let d : Surd := 4
  let A₀ : Val := 2 * (a * b + b * c + c * a) + 2 * π * (a + b + c) * d + 4 * π * d ^ 2
  A₀ - 9 * π + π * (3 - √7) ^ 2 + 8 * π * (3 * acos √(1 - (√7 / 4) ^ 2) - 1)

end BrepBench.offset.recessed_plate_grown_past_its_recess
