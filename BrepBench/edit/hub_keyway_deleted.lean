import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.hub_keyway_deleted

/-- A hub's keyway deleted, so that the bore is round again. -/
def solid (_ : Unit) : Res Solid :=
  let floor := lying (vec 0 (-1) 0) 5 +++ lying (vec 1 0 0) 1 +++ lying (vec (-1) 0 0) 1
  (cuts (drill 0 0 10 0 20) [drill 0 0 4 0 20, block (vec (-1) (-5) 0) (vec 1 0 20)]).edited (without floor)

def volume (_ : Unit) : Val := π * (10 ^ 2 - 4 ^ 2) * 20

def area (_ : Unit) : Val := 2 * π * (10 ^ 2 - 4 ^ 2) + 2 * π * 10 * 20 + 2 * π * 4 * 20

end BrepBench.edit.hub_keyway_deleted
