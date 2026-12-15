import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.half_torus

/-- Half a torus. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 10 2 ∩ halfSpace (vec (-1) 0 0) 0)

def volume (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 2
  π ^ 2 * (R * r ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 2
  2 * π ^ 2 * (R * r) + 2 * π * r ^ 2

end BrepBench.boolean.half_torus
