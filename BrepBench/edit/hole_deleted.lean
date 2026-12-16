import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.hole_deleted

/-- A drilled block's hole deleted, so that the block is whole again. -/
def solid (_ : Unit) : Res Solid := (block o (vec 20 10 10) \ drill 10 5 3 (-1) 11).edited (without cylinders)

def volume (_ : Unit) : Val := 20 * 10 * 10

def area (_ : Unit) : Val := 2 * (20 * 10 + 20 * 10 + 10 * 10)

end BrepBench.edit.hole_deleted
