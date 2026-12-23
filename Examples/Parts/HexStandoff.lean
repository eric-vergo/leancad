import LeanKernel

/-!
# HexStandoff

A hexagonal standoff of 8 mm across its flats and 25 mm long, drilled from both ends.
-/

open LeanKernel Solid

namespace Examples.Parts.HexStandoff

/-- The part. -/
def part : Res Solid :=
  let d := 8 / root 3
  .ok (cuts (extrude [(d, 0), (d / 2, 4), (-d / 2, 4), (-d, 0), (-d / 2, -4), (d / 2, -4)] 0 25)
    [cylinder (vec 0 0 (-1)) (vec 0 0 9) 1.65, frustum (vec 0 0 9) (vec 0 0 9.95) 1.65 0,
     cylinder (vec 0 0 16) (vec 0 0 26) 1.65, frustum (vec 0 0 16) (vec 0 0 15.05) 1.65 0])

/-- With all the edges of both hexagons chamfered by 0.5 mm. -/
def chamfered : Res Solid := do
  (← part).bevelled (fun p => (p.z == 0 || p.z == 25) && Surd.lt 9 (p.x * p.x + p.y * p.y)) (fun _ =>
      true) (.two 0.5 0.5)

end Examples.Parts.HexStandoff
