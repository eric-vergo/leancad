import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.l_block_riser_moved

/-- An L-block's step moved out. -/
def solid (_ : Unit) : Res Solid := do
(← (extrude [(0, 0), (40, 0), (40, 10), (15, 10), (15, 30), (0, 30)] (-20) 0).upright).edited (moving (vec 1 0 0) 15 10)

def volume (_ : Unit) : Val := (40 * 10 + 25 * 20) * 20

def area (_ : Unit) : Val := 2 * (40 * 10 + 25 * 20) + (40 + 10 + 15 + 20 + 25 + 30) * 20

end BrepBench.edit.l_block_riser_moved
