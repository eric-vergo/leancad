import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.l_block_sides

/-- An L-block with its sides drafted, about a concave edge. -/
def solid (_ : Unit) : Res Solid :=
  let corner := halfSpace (vec (-1) 0 0) (-10) ∩ halfSpace (vec 0 (-1) 0) (-10)
  (block o (vec 30 25 12)).diff corner |> lean upright 0 6

def volume (_ : Unit) : Val :=
  let A₀ : Surd := 450
  let H : Surd := 12
  let P₀ : Surd := 110
  let t : Surd := tand 6
  A₀ * H - P₀ * (t * H ^ 2) / 2 + 4 * t ^ 2 * H ^ 3 / 3

def area (_ : Unit) : Val :=
  let A₀ : Surd := 450
  let P₀ : Surd := 110
  let t : Surd := tand 6
  let H : Surd := 12
  A₀ + (A₀ - P₀ * (t * H) + 4 * t ^ 2 * H ^ 2) + (P₀ * H - 4 * (t * H ^ 2)) / cosd 6

end BrepBench.draft.l_block_sides
