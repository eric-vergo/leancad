import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.tori_common

/-- The intersection of two coaxial tori. -/
def solid (_ : Unit) : Res Solid := .ok (ring (vec 0 0 (-1)) zAxis 5 2 ∩ ring (vec 0 0 1) zAxis 5 2)

def volume (_ : Unit) : Val := 10 * π * (8 * π / 3 - 2 * √3)

def area (_ : Unit) : Val := 80 * π ^ 2 / 3

end BrepBench.boolean.tori_common
