import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.hole_tapered

/-- A hole drafted into a taper. -/
def solid (_ : Unit) : Res Solid := (block (vec (-15) (-15) 0) (vec 15 15 20) \ drill 0 0 6 0 20) |> lean cylinders 0 3

def volume (_ : Unit) : Val :=
  let a : Surd := 30
  let b : Surd := 30
  let c : Surd := 20
  let r₀ : Surd := 6
  let r₁ : Surd := r₀ + c * tand 3
  a * b * c - π * c * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2) / 3

def area (_ : Unit) : Val :=
  let a : Surd := 30
  let b : Surd := 30
  let c : Surd := 20
  let r₀ : Surd := 6
  let r₁ : Surd := r₀ + c * tand 3
  2 * (a * b) + 2 * (a + b) * c - π * r₀ ^ 2 - π * r₁ ^ 2 + π * (r₀ + r₁) * c / cosd 3

end BrepBench.draft.hole_tapered
