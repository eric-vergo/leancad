import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.slab_half_round

/-- A block whose top is filleted into a half-cylinder. -/
def solid (_ : Unit) : Res Solid := (block o (vec 10 4 6)).filleted (fun p => p.z = 6 && (p.y = 0 || p.y = 4)) 2

def volume (_ : Unit) : Val := 10 * (4 * 4 + π * 2 ^ 2 / 2)

def area (_ : Unit) : Val := 2 * (16 + 2 * π) + 40 + 2 * 40 + π * 2 * 10

end BrepBench.fillet.slab_half_round
