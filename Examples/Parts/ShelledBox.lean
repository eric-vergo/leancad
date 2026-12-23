import LeanKernel

/-!
# ShelledBox

A box of 80 by 60 by 40 mm, hollowed to a wall of 3 mm, with openings on top and in front.
-/

open LeanKernel Solid

namespace Examples.Parts.ShelledBox

/-- The part. -/
def part : Res Solid :=
  (block (vec 0 0 0) (vec 80 60 40)).hollowed 3 fun s => facing (vec 0 0 1) 40 s || facing (vec 0 (-1) 0) 0 s

/-- Open at the top only, with its outer upright edges and its floor rounded by 8 mm before it is hollowed. -/
def rounded : Res Solid := do
  let outside ← (block (vec 0 0 0) (vec 80 60 40)).filleted (fun p =>
      p.z == 0 || (p.z == 20 && (p.x == 0 || p.x == 80))) 8
  outside.hollowed 3 (facing (vec 0 0 1) 40)

/-- With one wall of 1.5 mm. -/
def oneWallThinner : Res Solid := do
  (← part).edited fun s => .ok (some (if (s.same (.plane (vec 1 0 0) 3)).isSome then .plane (vec 1 0 0) 1.5 else s))

end Examples.Parts.ShelledBox
