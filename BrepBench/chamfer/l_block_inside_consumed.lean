import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.l_block_inside_consumed

/-- An L-block whose inside corner is chamfered away. -/
def solid (_ : Unit) : Res Solid := insideL.bevelled (fun p => p.x = 3 && p.z = 3) planes (.two 7 7)

def volume (_ : Unit) : Val := 10 * (51 + 7 ^ 2 / 2)

def area (_ : Unit) : Val := 2 * (151 / 2) + 10 * (10 + 3 + 7 * √2 + 3 + 10)

end BrepBench.chamfer.l_block_inside_consumed
