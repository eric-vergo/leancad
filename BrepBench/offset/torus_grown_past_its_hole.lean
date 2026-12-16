import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.torus_grown_past_its_hole

/-- A torus offset outward past its hole. -/
def solid (_ : Unit) : Res Solid := (ring o zAxis 4 2).sharply 3 fun _ => false

def volume (_ : Unit) : Val :=
  let R : Surd := 4
  let s : Surd := 5
  let c : Surd := √(s ^ 2 - R ^ 2)
  let φ : Val := acos (R / s)
  2 * π * (π * (R * s ^ 2) + 2 * c ^ 3 / 3 - R * (s ^ 2 * φ - R * c))

def area (_ : Unit) : Val :=
  let R : Surd := 4
  let s : Surd := 5
  let φ : Val := acos (R / s)
  let c : Surd := √(s ^ 2 - R ^ 2)
  2 * π * (2 * (R * s) * (π - φ) + 2 * (s * c))

end BrepBench.offset.torus_grown_past_its_hole
