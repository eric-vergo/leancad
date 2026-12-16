import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.inscribed_ball_union

/-- The union of a cube and its inscribed ball. -/
def solid (_ : Unit) : Res Solid := .ok (cube 10 ∪ ball (vec 5 5 5) 5)

def volume (_ : Unit) : Val := 10 ^ 3

def area (_ : Unit) : Val := 6 * 10 ^ 2

end BrepBench.tangent.inscribed_ball_union
