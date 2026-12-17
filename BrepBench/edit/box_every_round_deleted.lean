import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.box_every_round_deleted

/-- A box with every edge filleted, all twenty fillet faces deleted. -/
def solid (_ : Unit) : Res Solid := do (← (block (vec 2 2 2) (vec 18 14 10)).grown 2).edited (without rounds)

def volume (_ : Unit) : Val := 20 * 16 * 12

def area (_ : Unit) : Val := 2 * (20 * 16 + 20 * 12 + 16 * 12)

end BrepBench.edit.box_every_round_deleted
