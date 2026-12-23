import LeanKernel

/-!
# HexSocketWrench

A socket for a hexagon of 13 mm, with a square drive of 9.5 mm at its other end.
-/

open LeanKernel Solid

namespace Examples.Parts.HexSocketWrench

/-- The part. -/
def part : Res Solid :=
  let d := 13.2 / root 3
  let body := cylinder (vec 0 0 0) (vec 0 0 14) 8.75 ∪ frustum (vec 0 0 14) (vec 0 0 16) 8.75 9
      ∪ cylinder (vec 0 0 16) (vec 0 0 28) 9
  .ok (cuts body [extrude [(d, 0), (d / 2, 6.6), (-d / 2, 6.6), (-d, 0), (-d / 2, -6.6), (d / 2, -6.6)] 16 29,
        block (vec (-4.8) (-4.8) (-1)) (vec 4.8 4.8 11), cylinder (vec 0 0 10) (vec 0 0 17) 4,
     cylinder (vec 0 0 5.5) (vec 10 0 5.5) 1.6])

end Examples.Parts.HexSocketWrench
