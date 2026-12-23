import LeanKernel

/-!
# PocketedPlate

A plate of 150 by 100 by 12 mm with two pockets that have round corners, and four holes.
-/

open LeanKernel Solid

namespace Examples.Parts.PocketedPlate

/-- A pocket between two corners, with corners of radius `r`, from the top down. -/
def pocket (x0 y0 x1 y1 r depth : Surd) : Res Solid := do
  let (start, legs) ← rounding [((x0, y0), r), ((x1, y0), r), ((x1, y1), r), ((x0, y1), r)]
  return extrudePath start legs (12 - depth) 13

/-- The plate with pockets `depth` deep. -/
def plate (depth : Surd) : Res Solid := do
  let holes := [(8, 8), (142, 8), (142, 92), (8, 92)].map fun ((x, y) : P2) =>
      cylinder (vec x y (-1)) (vec x y 13) 3.3
  return cuts (block (vec 0 0 0) (vec 150 100 12)) ([← pocket 16 16 70 84 6 depth,
      ← pocket 80 16 134 84 6 depth] ++ holes)

/-- The part. -/
def part : Res Solid := plate 8

/-- With pockets that leave a floor of 1.5 mm. -/
def thinnerFloor : Res Solid := plate 10.5

/-- With the edges around the floors of both pockets rounded by 3 mm, as a ball-nosed cutter leaves them. -/
def floorsRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 4) 3

/-- With a chamfer of 1 mm around the top of the plate. -/
def chamfered : Res Solid := do
  (← part).bevelled (fun p => p.z == 12 && (p.x == 0 || p.x == 150 || p.y == 0 || p.y == 100)) (fun _ =>
      true) (.two 1 1)

end Examples.Parts.PocketedPlate
