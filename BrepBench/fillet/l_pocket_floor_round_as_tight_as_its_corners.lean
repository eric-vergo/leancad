import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.l_pocket_floor_round_as_tight_as_its_corners

/-- A pocket's floor filleted as tightly as its corners are. -/
def solid (_ : Unit) : Res Solid :=
  do
  let pocket ← drawnRound [((-12, -12), 1), ((12, -12), 1), ((12, 0), 1), ((0, 0), 3), ((0, 12), 1), ((-12, 12), 1)] 3 9
  (block (vec (-20) (-20) 0) (vec 20 20 8) \ pocket).filleted (atHeight 3) 1

def volume (_ : Unit) : Val := 10700 - 38 * π / 3 - π ^ 2 / 2

def area (_ : Unit) : Val := 4720 + 55 * π + π ^ 2

end BrepBench.fillet.l_pocket_floor_round_as_tight_as_its_corners
