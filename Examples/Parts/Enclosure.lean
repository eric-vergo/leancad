import LeanKernel

/-!
# Enclosure

An enclosure of 120 by 80 by 35 mm, open at the top, with four screw bosses and two ribs.
-/

open LeanKernel Solid

namespace Examples.Parts.Enclosure

/-- The enclosure with walls `t` thick and corners rounded by `r`. -/
def box (t r : Surd) : Res Solid := do
  let (start, legs) ← rounding [((0, 0), r), ((120, 0), r), ((120, 80), r), ((0, 80), r)]
  let hollow ← (extrudePath start legs 0 35).hollowed t (facing (vec 0 0 1) 35)
  let bosses := [(12, 12), (108, 12), (108, 68), (12, 68)].map fun ((x, y) : P2) =>
      cylinder (vec x y 1) (vec x y 28) 4
  let holes := [(12, 12), (108, 12), (108, 68), (12, 68)].map fun ((x, y) : P2) =>
      cylinder (vec x y 10) (vec x y 29) 1.5
  let ribs := [block (vec 40 1 1) (vec 42 79 10), block (vec 78 1 1) (vec 80 79 10)]
  return cuts (unions (hollow :: bosses ++ ribs)) holes

/-- The part. -/
def part : Res Solid := box 2.5 5

/-- With walls of 1.6 mm. -/
def thinnerWall : Res Solid := box 1.6 5

/-- With a window for a connector in one side and three slots in another. -/
def windowed : Res Solid := do
  let slots := [30, 60, 90].map fun (x : Surd) => block (vec (x - 8) 70 15) (vec (x + 8) 90 18)
  return cuts (← part) (block (vec (-1) 30 12) (vec 5 50 22) :: slots)

/-- With the edge around its floor rounded by 2 mm outside. -/
def floorRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 0) 2

end Examples.Parts.Enclosure
