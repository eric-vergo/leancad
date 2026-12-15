import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.boss_on_plate

/-- A boss on a plate, its side drafted. -/
def solid (_ : Unit) : Res Solid := (block (vec (-20) (-20) 0) (vec 20 20 5) ∪ drill 0 0 8 5 17) |> lean cylinders 5 4

def volume (_ : Unit) : Val :=
  let a : Surd := 40
  let b : Surd := 40
  let c : Surd := 5
  let H : Surd := 12
  let r₀ : Surd := 8
  let r₁ : Surd := r₀ - H * tand 4
  a * b * c + π * H * (r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2) / 3

def area (_ : Unit) : Val :=
  let a : Surd := 40
  let b : Surd := 40
  let c : Surd := 5
  let r₀ : Surd := 8
  let H : Surd := 12
  let r₁ : Surd := r₀ - H * tand 4
  2 * (a * b) + 2 * (a + b) * c - π * r₀ ^ 2 + π * r₁ ^ 2 + π * (r₀ + r₁) * H / cosd 4

end BrepBench.draft.boss_on_plate
