import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.torus_in_drum

/-- A torus through a drum that touches its outer equator. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 10 3 ∪ drill 0 0 13 (-1) 1)

def volume (_ : Unit) : Val := 338 * π + 180 * π ^ 2 - 80 * √2 * π - 360 * π * acos √(1 - (1 / 3) ^ 2)

def area (_ : Unit) : Val := 2 * π * 13 * 2 + 2 * π * (13 ^ 2 - 40 * √8) + 6 * π * 2 * (π - 2 * acos √(1 - (1 / 3) ^ 2)) * 10

end BrepBench.tangent.torus_in_drum
