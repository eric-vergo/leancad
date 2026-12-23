import LeanKernel

/-!
# LeverArm

A lever with three bosses, 100 mm long, with a square hole at one end.
-/

open LeanKernel Solid

namespace Examples.Parts.LeverArm

/-- The part. -/
def part : Res Solid :=
  let arm := unions [block (vec 0 (-8) 0) (vec 100 8 8), cylinder (vec 0 0 0) (vec 0 0 20) 15,
      cylinder (vec 100 0 0) (vec 100 0 14) 11, cylinder (vec 55 0 0) (vec 55 0 14) 10]
  .ok (cuts arm [block (vec (-5) (-5) (-1)) (vec 5 5 21), cylinder (vec 100 0 (-1)) (vec 100 0 15) 5,
      cylinder (vec 55 0 (-1)) (vec 55 0 15) 4])

/-- With the upright inner corners at the bosses rounded by 4 mm. -/
def cornersRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 4 && p.y * p.y == 64) 4

/-- With the feet of the bosses on the arm rounded by 2 mm. -/
def bossesRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 8 && p.y * p.y != 64) 2

end Examples.Parts.LeverArm
