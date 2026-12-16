import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.l_block_step_deleted

/-- An L-block's step deleted, so that the block is whole again. -/
def solid (_ : Unit) : Res Solid := (lBlock 8).edited (without (lying (vec 1 0 0) 5 +++ lying (vec 0 1 0) 5))

def volume (_ : Unit) : Val := 20 * 15 * 8

def area (_ : Unit) : Val := 2 * (20 * 15 + 20 * 8 + 15 * 8)

end BrepBench.edit.l_block_step_deleted
