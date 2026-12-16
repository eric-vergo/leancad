import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.flat_cone_foot_round_deleted

/-- A flat cone with a filleted base edge, the fillet deleted. -/
def solid (_ : Unit) : Res Solid := do (← turnedRound [((0, 0), 0), ((6.5, 0), 0.15), ((0, 3.5), 0)]).edited (without tori)

def volume (_ : Unit) : Val :=
  let R : Surd := 13 / 2
  let H : Surd := 7 / 2
  π * R ^ 2 * H / 3

def area (_ : Unit) : Val :=
  let R : Surd := 13 / 2
  let H : Surd := 7 / 2
  π * R ^ 2 + π * R * √(R ^ 2 + H ^ 2)

end BrepBench.edit.flat_cone_foot_round_deleted
