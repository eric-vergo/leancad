import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.scale.viviani_union_a_thousand_times_larger

/-- The union of a ball and a cylinder half as wide that touches it from inside, a thousand times larger. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 10000 ∪ drill 5000 0 5000 (-12000) 12000)

def volume (_ : Unit) : Val := 10000 ^ 3 * (19 * π / 15 + 8 / 9)

def area (_ : Unit) : Val := 4.9 * π * 10000 ^ 2

end BrepBench.scale.viviani_union_a_thousand_times_larger
