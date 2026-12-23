import LeanKernel

/-!
# EnclosureLid

The lid of an enclosure: a plate with rounded corners, a lip and four countersunk holes.
-/

open LeanKernel Solid

namespace Examples.Parts.EnclosureLid

/-- The part. -/
def part : Res Solid := do
  let (start, legs) ← rounding [((0, 0), 5), ((120, 0), 5), ((120, 80), 5), ((0, 80), 5)]
  let (inner, lip) ← rounding [((2.7, 2.7), 2.3), ((117.3, 2.7), 2.3), ((117.3, 77.3), 2.3), ((2.7, 77.3), 2.3)]
  let (within, gap) ← rounding [((4.7, 4.7), 0.3), ((115.3, 4.7), 0.3), ((115.3, 75.3), 0.3), ((4.7, 75.3), 0.3)]
  let holes := [(12, 12), (108, 12), (108, 68), (12, 68)].flatMap fun ((x, y) : P2) =>
    [cylinder (vec x y (-5)) (vec x y 4) 1.7, frustum (vec x y 1.3) (vec x y 3.1) 1.7 3.5]
  return cuts (extrudePath start legs 0 3 ∪ (extrudePath inner lip (-3) 0 \ extrudePath within gap (-4) 0)) holes

/-- With the edge around its top rounded by 1.5 mm. -/
def rounded : Res Solid := do
  (← part).filleted (fun p => p.z == 3 && (p.x == 0 || p.x == 120 || p.y == 0 || p.y == 80)) 1.5

/-- With the edge around its top chamfered by 1 mm. -/
def chamfered : Res Solid := do
  (← part).bevelled (fun p => p.z == 3 &&
    ((p.x == 0 || p.x == 120 || p.y == 0 || p.y == 80) || (p.x.lt 5 && p.y.lt 5) || (Surd.lt 115 p.x && p.y.lt 5) ||
    (p.x.lt 5 && Surd.lt 75 p.y) || (Surd.lt 115 p.x && Surd.lt 75 p.y))) (fun _ => true) (.two 1 1)

end Examples.Parts.EnclosureLid
