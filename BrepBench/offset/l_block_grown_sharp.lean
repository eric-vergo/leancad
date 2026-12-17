import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.l_block_grown_sharp

/-- An L-shaped plate offset outward by 1, its edges kept sharp. -/
def solid (_ : Unit) : Res Solid :=
  ((block o (vec 20 15 8)).diff (halfSpace (vec (-1) 0 0) (-5) ∩ halfSpace (vec 0 (-1) 0) (-5))).sharply 1 fun _ => false

def volume (_ : Unit) : Val :=
  let t : Surd := 8
  let d : Surd := 1
  (t + 2 * d) * 224

def area (_ : Unit) : Val :=
  let t : Surd := 8
  let d : Surd := 1
  2 * 224 + (t + 2 * d) * 78

end BrepBench.offset.l_block_grown_sharp
