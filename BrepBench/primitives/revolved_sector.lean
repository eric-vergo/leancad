import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.primitives.revolved_sector

/-- A quarter of a washer. -/
def solid (_ : Unit) : Res Solid := .ok (sector (revolve washerOutline) 0 1)

def volume (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 6
  let h : Surd := 4
  π / 2 / 2 * (R ^ 2 - r ^ 2) * h

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 6
  let h : Surd := 4
  2 * (π / 2 / 2) * (R ^ 2 - r ^ 2) + π / 2 * (R + r) * h + 2 * (R - r) * h

end BrepBench.primitives.revolved_sector
