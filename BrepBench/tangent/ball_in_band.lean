import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.ball_in_band

/-- A ball in a band that touches its equator. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 ∪ drill 0 0 5 (-3) 3)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 2
  π * r ^ 2 * 6 + 2 * π * h ^ 2 * (3 * r - h) / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 2
  2 * π * r * 6 + 2 * π * (5 ^ 2 - 4 ^ 2) + 2 * 2 * π * (r * h)

end BrepBench.tangent.ball_in_band
