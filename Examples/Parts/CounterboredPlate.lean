import LeanKernel

/-!
# CounterboredPlate

A plate of 100 by 60 by 16 mm with four counterbored holes for M8 screws.
-/

open LeanKernel Solid

namespace Examples.Parts.CounterboredPlate

/-- The part. -/
def part : Res Solid :=
  let hole := fun ((x, y) : P2) => cylinder (vec x y (-1)) (vec x y 17) 4.5
      ∪ cylinder (vec x y 7.4) (vec x y 17) 7.5
  .ok (cuts (block (vec 0 0 0) (vec 100 60 16)) ([(15, 15), (85, 15), (85, 45), (15, 45)].map hole))

/-- With the four upright edges rounded by 8 mm and the top edges chamfered by 1 mm. -/
def eased : Res Solid := do
  let rounded ← (← part).filleted (fun p => (p.x == 0 || p.x == 100) && (p.y == 0 || p.y == 60)) 8
  let onHole := fun (p : P3) => [(15, 15), (85, 15), (85, 45), (15, 45)].any fun ((x, y) : P2) =>
      (p.x - x) * (p.x - x) + (p.y - y) * (p.y - y) == 7.5 * 7.5
  rounded.bevelled (fun p => p.z == 16 && !onHole p) (fun _ => true) (.two 1 1)

/-- With every edge of the block chamfered by 1 mm before the holes are drilled. -/
def chamfered : Res Solid := do
  let hole := fun ((x, y) : P2) => cylinder (vec x y (-1)) (vec x y 17) 4.5
      ∪ cylinder (vec x y 7.4) (vec x y 17) 7.5
  return cuts (← (block (vec 0 0 0) (vec 100 60 16)).chamferAll 1 true) ([(15, 15), (85, 15), (85, 45),
      (15, 45)].map hole)

end Examples.Parts.CounterboredPlate
