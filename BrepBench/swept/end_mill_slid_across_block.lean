import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.end_mill_slid_across_block

/-- An end mill slid straight across a block. -/
def solid (_ : Unit) : Res Solid :=
  do return block (vec 0 (-5) 0) (vec 20 5 10) \ (← carried (0, 0) (drum 2 8) (vec (-5) 0 7) [.to (vec 25 0 7)])

def volume (_ : Unit) : Val := 20 * 10 * 10 - 20 * (2 * 2) * 3

def area (_ : Unit) : Val := 1000 - 80 - 2 * 12 + 80 + 2 * 20 * 3

end BrepBench.swept.end_mill_slid_across_block
