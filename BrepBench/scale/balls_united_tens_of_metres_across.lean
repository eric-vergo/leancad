import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.scale.balls_united_tens_of_metres_across

/-- The union of two spheres tens of metres across. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 50000 ∪ ball (vec 20000 30000 60000) 40000)

def volume (_ : Unit) : Val :=
  let r₁ : Surd := 50000
  let r₂ : Surd := 40000
  let h₁ : Surd := 60000 / 7
  let h₂ : Surd := 80000 / 7
  4 * π * (r₁ ^ 3 + r₂ ^ 3) / 3 - π * h₁ ^ 2 * (3 * r₁ - h₁) / 3 - π * h₂ ^ 2 * (3 * r₂ - h₂) / 3

def area (_ : Unit) : Val :=
  let r₁ : Surd := 50000
  let r₂ : Surd := 40000
  let h₁ : Surd := 60000 / 7
  let h₂ : Surd := 80000 / 7
  4 * π * (r₁ ^ 2 + r₂ ^ 2) - 2 * π * (r₁ * h₁ + r₂ * h₂)

end BrepBench.scale.balls_united_tens_of_metres_across
