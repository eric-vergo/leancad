import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.cone_tip_on_a_ball_aslant

/-- A wide cone leaning on its tip on top of a small sphere, unioned with it. -/
def solid (_ : Unit) : Res Solid :=
  let a := vec 1 (-0.3) 6
  .ok (frustum (a.smul (8 * (sqrt 37.09).inv)) o 5 0 ∪ ball (vec 0 0 (-2)) 2)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let H : Surd := 8
  let r : Surd := 2
  π * R ^ 2 * H / 3 + 4 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let H : Surd := 8
  let r : Surd := 2
  π * R * √(R ^ 2 + H ^ 2) + π * R ^ 2 + 4 * π * r ^ 2

end BrepBench.tangent.cone_tip_on_a_ball_aslant
