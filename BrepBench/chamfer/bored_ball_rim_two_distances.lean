import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.bored_ball_rim_two_distances

/-- A bored ball whose rim is chamfered with two distances. -/
def solid (_ : Unit) : Res Solid := (ball o 5 \ drill 0 0 2 (-6) 6).bevelled (atHeight (root 21)) cylinders (.two 2 1)

def volume (_ : Unit) : Val := π * (209975 * √21 - 1776 * √231 - 150 * √11 - 2966) / 7500

def area (_ : Unit) : Val :=
  let z₁ : Surd := 49 * √21 / 50 - 3 * √11 / 25
  let ρ₁ : Surd := 49 / 25 + 3 * √231 / 50
  28 * √21 * π - 2 * π * 5 * (√21 - z₁) - 2 * π * 2 * 2 + π * (2 + ρ₁) * √((ρ₁ - 2) ^ 2 + (z₁ - √21 + 2) ^ 2)

end BrepBench.chamfer.bored_ball_rim_two_distances
