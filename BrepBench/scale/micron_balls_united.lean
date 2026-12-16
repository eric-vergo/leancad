import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.scale.micron_balls_united

/-- The union of two spheres a few microns across. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 0.005 ∪ ball (vec 0.002 0.003 0.006) 0.004)

def volume (_ : Unit) : Val :=
  let r₁ : Surd := 1 / 200
  let r₂ : Surd := 1 / 250
  let h₁ : Surd := 3 / 500 / 7
  let h₂ : Surd := 1 / 125 / 7
  4 * π * (r₁ ^ 3 + r₂ ^ 3) / 3 - π * h₁ ^ 2 * (3 * r₁ - h₁) / 3 - π * h₂ ^ 2 * (3 * r₂ - h₂) / 3

def area (_ : Unit) : Val :=
  let r₁ : Surd := 1 / 200
  let r₂ : Surd := 1 / 250
  let h₁ : Surd := 3 / 500 / 7
  let h₂ : Surd := 1 / 125 / 7
  4 * π * (r₁ ^ 2 + r₂ ^ 2) - 2 * π * (r₁ * h₁ + r₂ * h₂)

end BrepBench.scale.micron_balls_united
