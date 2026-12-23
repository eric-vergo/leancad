import LeanKernel

/-!
# HoseBarb

A hose barb for a hose of 12 mm, with a hexagon and a stub to screw in.
-/

open LeanKernel Solid

namespace Examples.Parts.HoseBarb

/-- The part. -/
def part : Res Solid :=
  let d := 22 / root 3
  let hex := extrude [(d, 0), (d / 2, 11), (-d / 2, 11), (-d, 0), (-d / 2, -11), (d / 2, -11)] 12 20
  let barb := fun (z : Surd) => frustum (vec 0 0 z) (vec 0 0 (z + 5)) 7 5.8
  .ok (cuts (unions [cylinder (vec 0 0 0) (vec 0 0 12) 8, hex, cylinder (vec 0 0 20) (vec 0 0 44) 5.8, barb 24,
      barb 31, barb 38])
    [cylinder (vec 0 0 (-1)) (vec 0 0 45) 4])

/-- With the corners of the hexagon turned off by a cone of 30°. -/
def cornersTurned : Res Solid := do
  let t := 1 / root 3
  return (← part) ∩ revolve [(0, -1), (13, -1), (13, 20 - 2 * t), (11, 20), (11, 46), (0, 46)]

end Examples.Parts.HoseBarb
