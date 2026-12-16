import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.ball_segment_rim_chamfered_to_its_center

/-- A sphere cut flat above its centre, its rim chamfered until the flat face is gone. -/
def solid (_ : Unit) : Res Solid := (ball o 5 ∩ halfSpace zAxis 3).bevelled (atHeight 3) planes (.two 4 1)

def volume (_ : Unit) : Val :=
  let z₁ : Surd := 147 / 50 - 6 * √11 / 25
  let ρ₁ : Surd := 98 / 25 + 9 * √11 / 50
  π * (25 * (z₁ + 5) - (z₁ ^ 3 + 125) / 3) + π * ρ₁ ^ 2 * (3 - z₁) / 3

def area (_ : Unit) : Val :=
  let z₁ : Surd := 147 / 50 - 6 * √11 / 25
  let ρ₁ : Surd := 98 / 25 + 9 * √11 / 50
  2 * π * 5 * (z₁ + 5) + π * ρ₁ * √(ρ₁ ^ 2 + (3 - z₁) ^ 2)

end BrepBench.chamfer.ball_segment_rim_chamfered_to_its_center
