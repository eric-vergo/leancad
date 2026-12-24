import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.pocket_walls

/-- A pocket with its walls drafted. -/
def solid (_ : Unit) : Res Solid :=
  let pocket := facing (vec (-1) 0 0) (-32) +++ facing (vec 1 0 0) 8 +++ facing (vec 0 (-1) 0) (-22) +++ facing (vec 0 1 0) 8
  (block o (vec 40 30 15) \ block (vec 8 8 5) (vec 32 22 15)) |> lean pocket 5 5

def volume (_ : Unit) : Val :=
  let a : Surd := 40
  let b : Surd := 30
  let c : Surd := 15
  let A₀ : Surd := 24 * 14
  let h : Surd := 10
  let P₀ : Surd := 76
  let t : Surd := tand 5
  a * b * c - (A₀ * h + P₀ * (t * h ^ 2) / 2 + 4 * t ^ 2 * h ^ 3 / 3)

def area (_ : Unit) : Val :=
  let a : Surd := 40
  let b : Surd := 30
  let c : Surd := 15
  let t : Surd := tand 5
  let h : Surd := 10
  let A₁ : Surd := (24 + 2 * (t * h)) * (14 + 2 * (t * h))
  let A₀ : Surd := 24 * 14
  let P₀ : Surd := 76
  2 * (a * b + b * c + c * a) - A₁ + A₀ + (P₀ * h + 4 * (t * h ^ 2)) / cosd 5

end BrepBench.draft.pocket_walls
