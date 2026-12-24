import LeanKernel

/-!
# HolePattern

A plate with a row of holes, whose walls are told apart by their numbers.
-/

open LeanKernel Solid

namespace Examples.Features.HolePattern

/-- How many holes there are. -/
def count : Nat := 4

/-- The plate. -/
def plate : Res Solid := feature do return block (vec 0 0 0) (vec 20 6 1)

/-- The holes. Their walls are `holes.1.wall` to `holes.4.wall`. -/
def holes : Res Solid := feature do
  return cuts (← plate) (numbered ((List.range count).map fun (i : Nat) =>
    let x : Surd := .ofRat (3 + 4 * i)
    cylinder (vec x 3 (-1)) (vec x 3 2) 1))

/-- The third hole with a chamfer. -/
def eased : Res Solid := feature do
  (← holes).chamferedOn [.edge "holes.3.wall" "plate.top"] (.two (1 / 4) (1 / 4))

end Examples.Features.HolePattern
