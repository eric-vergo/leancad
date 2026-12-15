import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.ball_in_a_paraboloid_cup

/-- A ball in a paraboloid cup that fits its bottom. -/
def solid (_ : Unit) : Res Solid := .ok (quadric 0 10 0 0 5 ∪ ball (vec 0 0 5) 5)

def volume (_ : Unit) : Val := 625 * π / 3

def area (_ : Unit) : Val := 50 * π / 3 * (3 * √3 - 1) + 50 * π - 25 * π + 50 * π

end BrepBench.tangent.ball_in_a_paraboloid_cup
