import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.box_all_edges

/-- A cube with every edge filleted. -/
def solid (_ : Unit) : Res Solid := (cube 10).opened 1

def volume (_ : Unit) : Val :=
  let r : Surd := 1
  8 ^ 3 + 6 * 8 ^ 2 * r + π / 4 * 96 * r ^ 2 + 4 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 1
  6 * 8 ^ 2 + π / 2 * 96 * r + 4 * π * r ^ 2

end BrepBench.fillet.box_all_edges
