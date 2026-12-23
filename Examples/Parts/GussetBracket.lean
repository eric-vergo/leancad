import LeanKernel

/-!
# GussetBracket

An angle bracket with a triangular rib between its two plates.
-/

open LeanKernel Solid

namespace Examples.Parts.GussetBracket

/-- The bracket, without rounds. -/
def part : Res Solid := do
  let plates := block (vec 0 0 0) (vec 60 50 5) ∪ block (vec 0 0 0) (vec 5 50 60)
  let rib ← (extrude [(5, 5), (55, 5), (5, 55)] (-28) (-22)).upright
  return cuts (plates ∪ rib) [cylinder (vec 40 11 (-1)) (vec 40 11 6) 3.3,
      cylinder (vec 40 39 (-1)) (vec 40 39 6) 3.3,
    cylinder (vec (-1) 11 40) (vec 6 11 40) 3.3, cylinder (vec (-1) 39 40) (vec 6 39 40) 3.3]

/-- With a round of 3 mm along both sides of the foot of the rib. -/
def ribRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 5 && (p.y == 22 || p.y == 28)) 3

/-- With all the welds that a casting has instead: every inner edge of the rib and the plates rounded by 3 mm. -/
def cast : Res Solid := do
  (← part).filleted (fun p => (p.z == 5 && p.x != 60 && (p.y == 22 || p.y == 28 || p.x == 5)) ||
    (p.x == 5 && p.z != 0 && (p.y == 22 || p.y == 28))) 3

end Examples.Parts.GussetBracket
