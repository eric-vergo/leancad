import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.rounded_box_sides

/-- A box with filleted vertical edges, its sides drafted together with the fillets. -/
def solid (_ : Unit) : Res Solid :=
  -- (Only the sides are drafted, not the internal planes where the parts meet.)
  let sides := cylinders +++ facing (vec 1 0 0) 30 +++ facing (vec (-1) 0 0) 0 +++ facing (vec 0 1 0) 20 +++ facing (vec 0 (-1) 0) 0
  unions ([block (vec 0 4 0) (vec 30 16 10), block (vec 4 0 0) (vec 26 20 10)] ++
    [(4, 4), (26, 4), (26, 16), (4, 16)].map fun (x, y) => drill x y 4 0 10) |> lean sides 0 5

def volume (_ : Unit) : Val :=
  let a : Surd := 30
  let b : Surd := 20
  let r : Surd := 4
  let A₀ : Val := a * b - (4 - π) * r ^ 2
  let H : Surd := 10
  let P₀ : Val := 2 * (a + b) - (8 - 2 * π) * r
  let t : Surd := tand 5
  A₀ * H - P₀ * (t * H ^ 2) / 2 + π * t ^ 2 * H ^ 3 / 3

def area (_ : Unit) : Val :=
  let a : Surd := 30
  let b : Surd := 20
  let r : Surd := 4
  let A₀ : Val := a * b - (4 - π) * r ^ 2
  let P₀ : Val := 2 * (a + b) - (8 - 2 * π) * r
  let t : Surd := tand 5
  let H : Surd := 10
  A₀ + (A₀ - P₀ * (t * H) + π * t ^ 2 * H ^ 2) + (P₀ * H - π * (t * H ^ 2)) / cosd 5

end BrepBench.draft.rounded_box_sides
