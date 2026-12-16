import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.napkin_ring_poles_near_its_rims

/-- A napkin ring whose sphere's poles lie just outside its rims. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 \ drill 0 0 3 (-6) 6)

def volume (_ : Unit) : Val :=
  let h : Surd := 2 * √(5 ^ 2 - 3 ^ 2)
  π * h ^ 3 / 6

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := 8
  let r : Surd := 3
  2 * π * (R * h) + 2 * π * (r * h)

end BrepBench.singular.napkin_ring_poles_near_its_rims
