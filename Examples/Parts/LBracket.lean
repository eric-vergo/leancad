import LeanKernel

/-!
# LBracket

An L-bracket of 6 mm plate, 80 by 60 and 40 wide, with a round in its corner and two holes in each leg.
-/

open LeanKernel Solid

namespace Examples.Parts.LBracket

/-- The bracket with an upright `wall` thick. -/
def bracket (wall : Surd) : Res Solid := do
  let legs := block (vec 0 0 0) (vec 80 40 6) ∪ block (vec 0 0 0) (vec wall 40 60)
  let rounded ← legs.filleted (fun p => p.x == wall && p.z == 6) 6
  return cuts rounded [cylinder (vec 35 20 (-1)) (vec 35 20 7) 4.5, cylinder (vec 62 20 (-1)) (vec 62 20 7) 4.5,
    cylinder (vec (-1) 20 28) (vec 7 20 28) 4.5, cylinder (vec (-1) 20 48) (vec 7 20 48) 4.5]

/-- The part. -/
def part : Res Solid := bracket 6

/-- With an upright of 4 mm. -/
def thinnerWall : Res Solid := bracket 4

/-- With a 1 mm chamfer along the outline on both sides. -/
def chamfered : Res Solid := do
  (← part).bevelled (fun p => p.y == 0 || p.y == 40) (fun _ => true) (.two 1 1)

end Examples.Parts.LBracket
