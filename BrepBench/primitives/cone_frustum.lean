import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.primitives.cone_frustum

/-- A truncated cone. -/
def solid (_ : Unit) : Res Solid := .ok (frustum o (vec 0 0 6) 5 2)

def volume (_ : Unit) : Val :=
  let h : Surd := 6
  let R : Surd := 5
  let r : Surd := 2
  π * h * (R ^ 2 + R * r + r ^ 2) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let r : Surd := 2
  let h : Surd := 6
  π * (R + r) * √(h ^ 2 + (R - r) ^ 2) + π * (R ^ 2 + r ^ 2)

end BrepBench.primitives.cone_frustum
