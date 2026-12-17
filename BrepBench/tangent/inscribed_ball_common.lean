import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.inscribed_ball_common

/-- The intersection of a cube and its inscribed ball. -/
def solid (_ : Unit) : Res Solid := .ok (cube 10 ∩ ball (vec 5 5 5) 5)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  4 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  4 * π * r ^ 2

end BrepBench.tangent.inscribed_ball_common
