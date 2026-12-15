import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.primitives.revolved_washer

/-- A washer. -/
def solid (_ : Unit) : Res Solid := .ok (revolve washerOutline)

def volume (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 6
  let h : Surd := 4
  π * (R ^ 2 - r ^ 2) * h

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 6
  let h : Surd := 4
  2 * π * (R ^ 2 - r ^ 2) + 2 * π * (R + r) * h

end BrepBench.primitives.revolved_washer
