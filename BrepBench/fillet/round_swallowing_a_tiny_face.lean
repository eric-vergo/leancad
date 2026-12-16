import BrepBench.util
import LeanKernel.Round
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.round_swallowing_a_tiny_face

/-- A broken edge filleted over. -/
def solid (_ : Unit) : Res Solid :=
  let block := extrude [(0, 0), (10, 0), (10, 9.9999), (9.9999, 10), (0, 10)] 0 5
  block.rounded fun p => if p.x = 10 && p.y = 9.9999 || p.x = 9.9999 && p.y = 10 then some 1 else none

def volume (_ : Unit) : Val :=
  let r : Surd := 1
  5 * (100 - (1 - π / 4) * r ^ 2)

def area (_ : Unit) : Val :=
  let r : Surd := 1
  2 * (100 - (1 - π / 4) * r ^ 2) + 5 * (40 - 2 * r + π * r / 2)

end BrepBench.fillet.round_swallowing_a_tiny_face
