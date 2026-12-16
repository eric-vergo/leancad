import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.countersink_deleted

/-- A hole's countersink deleted, so that the hole runs straight up to the top. -/
def solid (_ : Unit) : Res Solid :=
  (cuts (block o (vec 20 10 10)) [drill 10 5 2 (-1) 11, frustum (vec 10 5 10) (vec 10 5 8) 4 2]).edited (without cones)

def volume (_ : Unit) : Val := 20 * 10 * 10 - π * 2 ^ 2 * 10

def area (_ : Unit) : Val := 1000 - 2 * π * 2 ^ 2 + 2 * π * 2 * 10

end BrepBench.edit.countersink_deleted
