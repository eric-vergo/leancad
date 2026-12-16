import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.wide_cone_tip_on_a_block_aslant

/-- A wide cone leaning on its tip on a block, unioned with it. -/
def solid (_ : Unit) : Res Solid :=
  let a := vec 1 0.3 3
  .ok (block (vec (-10) (-10) (-4)) (vec 10 10 0) ∪ frustum (a.smul (3 * (sqrt 10.09).inv)) o 3 0)

def volume (_ : Unit) : Val :=
  let R : Surd := 3
  let H : Surd := 3
  20 * 20 * 4 + π * R ^ 2 * H / 3

def area (_ : Unit) : Val :=
  let R : Surd := 3
  let H : Surd := 3
  2 * (20 * 20 + 20 * 4 + 20 * 4) + π * R * √(R ^ 2 + H ^ 2) + π * R ^ 2

end BrepBench.tangent.wide_cone_tip_on_a_block_aslant
