import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.primitives.torus

/-- A torus. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 10 2)

def volume (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 2
  2 * π ^ 2 * (R * r ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 2
  4 * π ^ 2 * (R * r)

end BrepBench.primitives.torus
