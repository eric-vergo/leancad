import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.rounded_pocket_walls

/-- A pocket with rounded corners and its walls drafted. -/
def solid (_ : Unit) : Res Solid :=
  let sides := cylinders +++ facing (vec 1 0 0) 32 +++ facing (vec (-1) 0 0) (-8) +++ facing (vec 0 1 0) 22 +++ facing (vec 0 (-1) 0) (-8)
  -- Each corner's round is only used beyond its own axis.
  let round := fun x y lo hi => drill x y 4 5 15 ∩ block lo hi
  let pocket := unions [block (vec 8 12 5) (vec 32 18 15), block (vec 12 8 5) (vec 28 22 15),
    round 12 12 (vec 0 0 5) (vec 12 12 15), round 28 12 (vec 28 0 5) (vec 40 12 15),
    round 28 18 (vec 28 18 5) (vec 40 30 15), round 12 18 (vec 0 18 5) (vec 12 30 15)]
  (block o (vec 40 30 15) \ pocket) |> lean sides 5 5

def volume (_ : Unit) : Val :=
  let a : Surd := 40
  let b : Surd := 30
  let c : Surd := 15
  let r : Surd := 4
  let A₀ : Val := 24 * 14 - (4 - π) * r ^ 2
  let h : Surd := 10
  let P₀ : Val := 76 - (8 - 2 * π) * r
  let t : Surd := tand 5
  a * b * c - (A₀ * h + P₀ * (t * h ^ 2) / 2 + π * t ^ 2 * h ^ 3 / 3)

def area (_ : Unit) : Val :=
  let a : Surd := 40
  let b : Surd := 30
  let c : Surd := 15
  let r : Surd := 4
  let A₀ : Val := 24 * 14 - (4 - π) * r ^ 2
  let P₀ : Val := 76 - (8 - 2 * π) * r
  let t : Surd := tand 5
  let h : Surd := 10
  let A₁ : Val := A₀ + P₀ * (t * h) + π * t ^ 2 * h ^ 2
  2 * (a * b + b * c + c * a) - A₁ + A₀ + (P₀ * h + π * (t * h ^ 2)) / cosd 5

end BrepBench.draft.rounded_pocket_walls
