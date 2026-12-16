import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.block_bevel_deleted

/-- A block's edge chamfer deleted, so that the top and the side meet again. -/
def solid (_ : Unit) : Res Solid := do
(← (block o (vec 20 10 10)).bevelled (fun p => p.x = 20 && p.z = 10) planes (.two 3 3)).edited (without (lying (vec 1 0 1) 27))

def volume (_ : Unit) : Val := 20 * 10 * 10

def area (_ : Unit) : Val := 2 * (20 * 10 + 20 * 10 + 10 * 10)

end BrepBench.edit.block_bevel_deleted
