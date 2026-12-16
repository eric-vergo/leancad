import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.scale.balls_united_a_million_from_the_origin

/-- The union of two spheres a million from the origin. -/
def solid (_ : Unit) : Res Solid := .ok (ball (vec 600000 (-800000) 0) 5 ∪ ball (vec 600002 (-799997) 6) 4)

def volume (_ : Unit) : Val :=
  let r₁ : Surd := 5
  let r₂ : Surd := 4
  let h₁ : Surd := 6 / 7
  let h₂ : Surd := 8 / 7
  4 * π * (r₁ ^ 3 + r₂ ^ 3) / 3 - π * h₁ ^ 2 * (3 * r₁ - h₁) / 3 - π * h₂ ^ 2 * (3 * r₂ - h₂) / 3

def area (_ : Unit) : Val :=
  let r₁ : Surd := 5
  let r₂ : Surd := 4
  let h₁ : Surd := 6 / 7
  let h₂ : Surd := 8 / 7
  4 * π * (r₁ ^ 2 + r₂ ^ 2) - 2 * π * (r₁ * h₁ + r₂ * h₂)

end BrepBench.scale.balls_united_a_million_from_the_origin
