import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.scale.viviani_cut_a_thousand_times_larger

/-- A ball minus a cylinder half as wide that touches it from inside, a thousand times larger. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 10000 \ drill 5000 0 5000 (-12000) 12000)

def volume (_ : Unit) : Val := 10000 ^ 3 * (2 * π / 3 + 8 / 9)

def area (_ : Unit) : Val := 2 * π * 10000 ^ 2 + 8 * 10000 ^ 2

end BrepBench.scale.viviani_cut_a_thousand_times_larger
