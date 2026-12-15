import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.l_block_open_top_sharp

/-- An L-shaped plate shelled with its top open, the wall at its inside corner kept sharp. -/
def solid (_ : Unit) : Res Solid :=
  ((block o (vec 20 15 8)).diff (halfSpace (vec (-1) 0 0) (-5) ∩ halfSpace (vec 0 (-1) 0) (-5))).shell 1 top

def volume (_ : Unit) : Val := 8 * 150 - 7 * 84

def area (_ : Unit) : Val := 710 + 66 + 84 + 7 * 62

end BrepBench.shell.l_block_open_top_sharp
