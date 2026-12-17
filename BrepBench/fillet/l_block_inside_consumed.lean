import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.l_block_inside_consumed

/-- An L-block whose inside corner is filleted away. -/
def solid (_ : Unit) : Res Solid := insideL.filleted (fun p => p.x = 3 && p.z = 3) 7

def volume (_ : Unit) : Val :=
  let r : Surd := 7
  10 * (10 ^ 2 - π * r ^ 2 / 4)

def area (_ : Unit) : Val := 2 * (100 - 49 * π / 4) + 10 * (10 + 3 + 7 * π / 2 + 3 + 10)

end BrepBench.fillet.l_block_inside_consumed
