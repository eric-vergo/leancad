import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.l_block_open_at_its_step_sharp

/-- An L-shaped block shelled inward open at its step, the wall rising past the opening kept. -/
def solid (_ : Unit) : Res Solid := stepBlock.shell 1 (facing (vec 0 (-1) 0) (-5))

def volume (_ : Unit) : Val := 3500 - 18 * 114

def area (_ : Unit) : Val := 1650 + 48 + (72 + 324 + 324 + 54 + 252 + 2 * 114 + 18)

end BrepBench.shell.l_block_open_at_its_step_sharp
