import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.drilled_block_open_at_its_bore

/-- A drilled block shelled open at its bore. -/
def solid (_ : Unit) : Res Solid := (block o (vec 20 20 10) \ drill 10 10 3 (-1) 11).shell 1 fun s => s.kind = "cylinder"

def volume (_ : Unit) : Val := 4000 - 90 * π - 8 * (324 - 9 * π)

def area (_ : Unit) : Val := 2824 - 24 * π

end BrepBench.shell.drilled_block_open_at_its_bore
