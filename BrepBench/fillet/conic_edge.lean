import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.conic_edge

/-- A block with an edge blended by a parabola, 3 in from it on either face. -/
def solid (_ : Unit) : Res Solid := do
  return ((block o (vec 20 10 10) \ block (vec 17 (-1) 7) (vec 21 11 11)) ∪ (← (block (vec 17 7 (-10)) (vec 20 10 0) ∩ parabolic (17, 10) (20, 10) (20, 7)).placed o (vec 1 0 0) (vec 0 0 1) (vec 0 (-1) 0)))

def volume (_ : Unit) : Val := 2000 - 10 * (3 * 3 / 2 - 2 / 3 * (3 * 3 / 2))

def area (_ : Unit) : Val := 967 + 15 * √2 * Val.log (1 + √2)

end BrepBench.fillet.conic_edge
