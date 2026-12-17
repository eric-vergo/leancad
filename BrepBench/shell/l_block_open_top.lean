import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.l_block_open_top

/-- An L-shaped plate shelled with its top open, the wall at its inside corner filleted. -/
def solid (_ : Unit) : Res Solid := (lBlock 8).hollowed 1 top

def volume (_ : Unit) : Val := 8 * 150 - 7 * (85 - π / 4)

def area (_ : Unit) : Val := 1280 + 7 * π / 2

end BrepBench.shell.l_block_open_top
