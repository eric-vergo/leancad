import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.box_one_edge

/-- A cube with one edge filleted. -/
def solid (_ : Unit) : Res Solid := (cube 10).filleted (fun p => p.x = 10 && p.y = 10) 2

def volume (_ : Unit) : Val :=
  let r : Surd := 2
  1000 - r ^ 2 * (1 - π / 4) * 10

def area (_ : Unit) : Val :=
  let r : Surd := 2
  600 - 2 * r * 10 + π / 2 * r * 10 - 2 * r ^ 2 * (1 - π / 4)

end BrepBench.fillet.box_one_edge
