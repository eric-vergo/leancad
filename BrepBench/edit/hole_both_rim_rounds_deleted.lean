import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.hole_both_rim_rounds_deleted

/-- A drilled block's two hole-rim fillets deleted, so that the faces and the bore meet again at both ends. -/
def solid (_ : Unit) : Res Solid := do
(← (block o (vec 20 10 10) \ drill 10 5 2 (-1) 11).filleted (fun p => onHole p) 1).edited (without tori)

def volume (_ : Unit) : Val := 20 * 10 * 10 - π * 2 ^ 2 * 10

def area (_ : Unit) : Val := 2 * (20 * 10 + 20 * 10 + 10 * 10) - 2 * π * 2 ^ 2 + 2 * π * 2 * 10

end BrepBench.edit.hole_both_rim_rounds_deleted
