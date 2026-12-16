import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.conic_edge

/-- A block with an edge blended by a parabola, set back 3 from the edge on either face. -/
def solid (_ : Unit) : Res Solid :=
  (block (vec 0 0 0) (vec 20 10 10)).blended (fun p => p.x == 20 && p.z == 10) (fun _ => false) (.two 3 3) 1

def volume (_ : Unit) : Val := 2000 - 10 * (3 * 3 / 2 - 2 / 3 * (3 * 3 / 2))

def area (_ : Unit) : Val := 967 + 15 * √2 * Val.log (1 + √2)

end BrepBench.fillet.conic_edge
