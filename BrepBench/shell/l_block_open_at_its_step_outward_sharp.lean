import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.l_block_open_at_its_step_outward_sharp

/-- An L-shaped block shelled outward open at its step, the walls beyond the opening kept. -/
def solid (_ : Unit) : Res Solid := do return (← stepBlock.sharply 1 (facing (vec 0 (-1) 0) (-5))) \ stepBlock

def volume (_ : Unit) : Val := 22 * 244 - 3500

def area (_ : Unit) : Val := 1650 + 20 + (2 * 244 + 22 * 73) + 50

end BrepBench.shell.l_block_open_at_its_step_outward_sharp
