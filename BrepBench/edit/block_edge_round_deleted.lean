import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.block_edge_round_deleted

/-- A block's edge fillet deleted, so that the top and the side meet again. -/
def solid (_ : Unit) : Res Solid := do
(← (block o (vec 20 10 10)).filleted (fun p => p.x = 20 && p.z = 10) 2).edited (without cylinders)

def volume (_ : Unit) : Val := 20 * 10 * 10

def area (_ : Unit) : Val := 2 * (20 * 10 + 20 * 10 + 10 * 10)

end BrepBench.edit.block_edge_round_deleted
