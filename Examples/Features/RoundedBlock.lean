import LeanKernel

/-!
# RoundedBlock

A block with a hole through it and a round along one edge, as a chain of features.
-/

open LeanKernel Solid

namespace Examples.Features.RoundedBlock

/-- The block. Its faces are `base.top`, `base.left` and so on. -/
def base : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)

/-- With a hole. Its wall is `drilled.wall`. -/
def drilled : Res Solid := feature do
  return (← base) \ cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)

/-- With a round along the edge of the block between its top and its right side. -/
def rounded : Res Solid := feature do
  (← drilled).filletedOn [.edge "base.top" "base.right"] (1 / 4)

/-- With a chamfer round the hole. -/
def eased : Res Solid := feature do
  (← rounded).chamferedOn [.edge "drilled.wall" "base.top"] (.two (1 / 8) (1 / 8))

/-- The chamfer left out. -/
def plain : Res Solid := suppressed rounded <| feature do
  (← rounded).chamferedOn [.edge "drilled.wall" "base.top"] (.two (1 / 8) (1 / 8))

/-- A round of an edge that is not there: it is refused, and says so. -/
def lost : Res Solid := feature do
  (← drilled).filletedOn [.edge "base.top" "base.lid"] (1 / 4)

/-- A feature on a refused one is refused with the same reason, and names the one that refused. -/
def after : Res Solid := feature do
  return (← lost) ∪ ball (vec 0 0 0) 1

end Examples.Features.RoundedBlock
