import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.torus_nearly_horn

/-- A torus whose hole is nearly closed. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 5 4.99)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let r : Surd := 499 / 100
  2 * π ^ 2 * (R * r ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let r : Surd := 499 / 100
  4 * π ^ 2 * (R * r)

end BrepBench.geometry.torus_nearly_horn
