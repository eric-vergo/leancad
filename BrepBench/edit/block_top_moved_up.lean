import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.block_top_moved_up

/-- A drilled block's top moved up. -/
def solid (_ : Unit) : Res Solid := (block o (vec 40 30 10) \ drill 20 15 5 (-1) 11).edited (moving zAxis 10 6)

def volume (_ : Unit) : Val := (40 * 30 - π * 5 ^ 2) * 16

def area (_ : Unit) : Val := 2 * (40 * 30 - π * 5 ^ 2) + 2 * (40 + 30) * 16 + 2 * π * 5 * 16

end BrepBench.edit.block_top_moved_up
