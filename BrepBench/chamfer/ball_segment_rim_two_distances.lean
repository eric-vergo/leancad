import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.ball_segment_rim_two_distances

/-- A sphere cut flat above its centre, its rim chamfered with two distances. -/
def solid (_ : Unit) : Res Solid := (ball o 5 ∩ halfSpace zAxis 3).bevelled (atHeight 3) planes (.two 2 1)

def volume (_ : Unit) : Val := π * (1114573 - 12258 * √11) / 7500

def area (_ : Unit) : Val :=
  let z₁ : Surd := 147 / 50 - 6 * √11 / 25
  let ρ₁ : Surd := 98 / 25 + 9 * √11 / 50
  96 * π - 2 * π * 5 * (3 - z₁) - π * (4 ^ 2 - 2 ^ 2) + π * (2 + ρ₁) * √((ρ₁ - 2) ^ 2 + (3 - z₁) ^ 2)

end BrepBench.chamfer.ball_segment_rim_two_distances
