import LeanKernel

/-!
# CutCube

A cube cut twice into bodies with names, one of which is then rounded.
-/

open LeanKernel Solid

namespace Examples.Features.CutCube

/-- The cube. -/
def cube : Res Solid := feature do return block (vec (-3) (-3) (-3)) (vec 3 3 3)

/-- What the first split cuts with: the inside is above `z = 1`. -/
def lid : Res Solid := feature do return halfSpace (vec 0 0 (-1)) (-1)

/-- What the second split cuts with: a cylinder, which goes through the lower body and does not reach the upper one. -/
def bore : Res Solid := feature do return cylinder (vec 0 0 (-4)) (vec 0 0 0) 1

/-- Two bodies, `top.inside` and `top.outside`. -/
def top : Res Bodies := feature do (← cube).split (← lid)

/-- Three bodies: `top.inside`, `top.outside.core.inside` and `top.outside.core.outside`. -/
def core : Res Bodies := feature do (← top).split (← bore)

/-- The upper body with one of its upright edges rounded. The others are as they were. -/
def eased : Res Bodies := feature do
  (← core).on "top.inside" fun s => s.filletedOn [.edge "cube.front" "cube.left"] (1 / 2)

end Examples.Features.CutCube
