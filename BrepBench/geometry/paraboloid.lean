import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.paraboloid

/-- A solid paraboloid, its vertex at the origin. -/
def solid (_ : Unit) : Res Solid := .ok (quadric 0 8 0 0 8)

def volume (_ : Unit) : Val := 256 * π

def area (_ : Unit) : Val := 32 * π / 3 * (5 * √5 - 1) + 64 * π

end BrepBench.geometry.paraboloid
