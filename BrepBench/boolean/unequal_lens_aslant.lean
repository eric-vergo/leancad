import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.unequal_lens_aslant

/-- A lens of two unequal spheres, one placed obliquely. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5.511 ∩ ball (vec 4.231 3.467 2.653) 3.317)

def volume (_ : Unit) : Val :=
  let r₁ : Surd := 5511 / 1000
  let d : Surd := √((4231 / 1000) ^ 2 + (3467 / 1000) ^ 2 + (2653 / 1000) ^ 2)
  let r₂ : Surd := 3317 / 1000
  let x : Surd := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)
  let h₁ : Surd := r₁ - x
  let h₂ : Surd := r₂ - (d - x)
  π * h₁ ^ 2 * (3 * r₁ - h₁) / 3 + π * h₂ ^ 2 * (3 * r₂ - h₂) / 3

def area (_ : Unit) : Val :=
  let r₁ : Surd := 5511 / 1000
  let d : Surd := √((4231 / 1000) ^ 2 + (3467 / 1000) ^ 2 + (2653 / 1000) ^ 2)
  let r₂ : Surd := 3317 / 1000
  let x : Surd := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)
  let h₁ : Surd := r₁ - x
  let h₂ : Surd := r₂ - (d - x)
  2 * π * r₁ * h₁ + 2 * π * r₂ * h₂

end BrepBench.boolean.unequal_lens_aslant
