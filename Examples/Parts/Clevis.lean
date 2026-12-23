import LeanKernel

/-!
# Clevis

A clevis with two round ears, a hole for a pin through both and a threaded shank's hole behind.
-/

open LeanKernel Solid

namespace Examples.Parts.Clevis

/-- The clevis with a gap of `gap` between its ears. -/
def clevis (gap : Surd) : Solid :=
  let side := gap / 2
  let body := block (vec (-20) (-20) 0) (vec 20 20 55) ∪ cylinder (vec (-20) 0 55) (vec 20 0 55) 20
  cuts body [block (vec (-side) (-21) 22) (vec side 21 80), cylinder (vec (-21) 0 55) (vec 21 0 55) 8,
      cylinder (vec 0 0 (-1)) (vec 0 0 23) 7]

/-- The part. -/
def part : Res Solid := .ok (clevis 18)

/-- The part with a gap of 24 mm. -/
def widerGap : Res Solid := .ok (clevis 24)

/-- With the four upright edges of the base chamfered by 4 mm. -/
def chamfered : Res Solid := do
  (← part).bevelled (fun p => p.x * p.x == 400 && p.y * p.y == 400) (fun _ => true) (.two 4 4)

/-- With the bottom of the gap rounded by 3 mm. -/
def gapRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 22 && p.x * p.x == 81) 3

end Examples.Parts.Clevis
