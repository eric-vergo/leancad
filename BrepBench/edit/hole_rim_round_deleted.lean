import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.hole_rim_round_deleted

/-- A drilled block's hole-rim fillet deleted, so that the top and the bore meet again. -/
def solid (_ : Unit) : Res Solid := do
(← (block o (vec 20 10 10) \ drill 10 5 2 (-1) 11).filleted (fun p => onHole p && p.z = 10) 1).edited (without tori)

def volume (_ : Unit) : Val := 20 * 10 * 10 - π * 2 ^ 2 * 10

def area (_ : Unit) : Val := 2 * (20 * 10 + 20 * 10 + 10 * 10) - 2 * π * 2 ^ 2 + 2 * π * 2 * 10

end BrepBench.edit.hole_rim_round_deleted
