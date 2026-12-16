import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.drilled_block_open_top

/-- A drilled block shelled with its top open. The bore becomes a tube standing in the cup. -/
def solid (_ : Unit) : Res Solid := (block o (vec 20 20 10) \ drill 10 10 3 (-1) 11).shell 1 (facing zAxis 10)

def volume (_ : Unit) : Val := 4000 - 90 * π - (18 * 18 * 9 - 16 * π * 9)

def area (_ : Unit) : Val := 2248 + 114 * π

end BrepBench.shell.drilled_block_open_top
