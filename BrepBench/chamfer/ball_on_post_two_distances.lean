import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.ball_on_post_two_distances

/-- A ball on a post, the concave edge between them chamfered with two distances. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 3 0 10 ∪ ball (vec 0 0 10) 5).bevelled (atHeight 6) cylinders (.two 2 1)

def volume (_ : Unit) : Val := π * (1620386 + 10431 * √11) / 7500

def area (_ : Unit) : Val :=
  let z₁ : Surd := 152 / 25 + 9 * √11 / 50
  let ρ₁ : Surd := 147 / 50 + 6 * √11 / 25
  135 * π - 2 * π * 3 * 2 - 2 * π * 5 * (z₁ - 6) + π * (3 + ρ₁) * √((ρ₁ - 3) ^ 2 + (z₁ - 4) ^ 2)

end BrepBench.chamfer.ball_on_post_two_distances
