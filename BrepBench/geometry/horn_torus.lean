import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.horn_torus

/-- A horn torus. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 5 5)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let r : Surd := 5
  2 * π ^ 2 * (R * r ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let r : Surd := 5
  4 * π ^ 2 * (R * r)

end BrepBench.geometry.horn_torus
