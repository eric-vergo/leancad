import LeanKernel

/-!
# CapScrew

A socket head cap screw M10 by 40, without its thread.
-/

open LeanKernel Solid

namespace Examples.Parts.CapScrew

/-- The part. -/
def part : Res Solid := do
  let d := 8 / root 3
  let head ← (cylinder (vec 0 0 0) (vec 0 0 10) 8).bevelled (fun p => p.z == 10) (fun _ => true) (.two 1 1)
  let shank ← (cylinder (vec 0 0 (-40)) (vec 0 0 0) 5).bevelled (fun p => p.z == -40) (fun _ => true) (.two 1.5 1.5)
  let socket := extrude [(d, 0), (d / 2, 4), (-d / 2, 4), (-d, 0), (-d / 2, -4), (d / 2, -4)] 5 11
      ∪ frustum (vec 0 0 5) (vec 0 0 3) 4 0
  return (head ∪ shank) \ socket

/-- With a round of 0.5 mm under its head. -/
def underheadRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 0 && p.x * p.x + p.y * p.y == 25) 0.5

end Examples.Parts.CapScrew
