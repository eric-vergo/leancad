import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.l_block_inside_round_deleted

/-- An L-block's inside corner fillet deleted, so that the corner is sharp again. -/
def solid (_ : Unit) : Res Solid := do (← (lBlock 8).filleted (fun p => p.x = 5 && p.y = 5) 2).edited (without cylinders)

def volume (_ : Unit) : Val := 150 * 8

def area (_ : Unit) : Val := 2 * 150 + 70 * 8

end BrepBench.edit.l_block_inside_round_deleted
