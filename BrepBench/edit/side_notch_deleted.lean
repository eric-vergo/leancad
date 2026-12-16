import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.side_notch_deleted

/-- A half-round notch in a block's side deleted, so that the side closes over it. -/
def solid (_ : Unit) : Res Solid := (block o (vec 20 10 10) \ drill 10 0 3 (-1) 11).edited (without cylinders)

def volume (_ : Unit) : Val := 20 * 10 * 10

def area (_ : Unit) : Val := 2 * (20 * 10 + 20 * 10 + 10 * 10)

end BrepBench.edit.side_notch_deleted
