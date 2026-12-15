import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.block_ridge

/-- A block whose top is chamfered into a ridge. -/
def solid (_ : Unit) : Res Solid :=
  (block o (vec 10 4 6)).bevelled (fun p => p.z = 6 && (p.y = 0 || p.y = 4)) planes (.two 2 2)

def volume (_ : Unit) : Val := 10 * (4 * 4 + 4 * 2 / 2)

def area (_ : Unit) : Val := 2 * 20 + 40 + 2 * 40 + 2 * 2 * √2 * 10

end BrepBench.chamfer.block_ridge
