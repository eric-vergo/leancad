import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.viviani_union

/-- The union of a ball and a cylinder half as wide that touches it from inside. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 10 ∪ drill 5 0 5 (-12) 12)

def volume (_ : Unit) : Val := 10 ^ 3 * (19 * π / 15 + 8 / 9)

def area (_ : Unit) : Val := 4.9 * π * 10 ^ 2

end BrepBench.tangent.viviani_union
