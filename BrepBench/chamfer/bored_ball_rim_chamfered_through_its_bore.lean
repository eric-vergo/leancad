import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.bored_ball_rim_chamfered_through_its_bore

/-- A bored ball whose rim is chamfered the whole length of its bore. -/
def solid (_ : Unit) : Res Solid :=
  (ball o 5 \ drill 0 0 2 (-6) 6).bevelled (atHeight (root 21)) cylinders (.two (2 * root 21) 1)

def volume (_ : Unit) : Val :=
  let z₁ : Surd := 49 * √21 / 50 - 3 * √11 / 25
  let H : Surd := z₁ + √21
  let ρ₁ : Surd := 49 / 25 + 3 * √231 / 50
  π * (25 * H - (z₁ ^ 3 + 21 * √21) / 3) - π * H * (2 ^ 2 + 2 * ρ₁ + ρ₁ ^ 2) / 3

def area (_ : Unit) : Val :=
  let z₁ : Surd := 49 * √21 / 50 - 3 * √11 / 25
  let H : Surd := z₁ + √21
  let ρ₁ : Surd := 49 / 25 + 3 * √231 / 50
  2 * π * 5 * H + π * (2 + ρ₁) * √((ρ₁ - 2) ^ 2 + H ^ 2)

end BrepBench.chamfer.bored_ball_rim_chamfered_through_its_bore
