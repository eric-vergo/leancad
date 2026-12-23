import LeanKernel

/-!
# SlottedExtrusion

A piece of 100 mm of a slotted aluminium profile of 40 by 40 mm with a bore in its core.
-/

open LeanKernel Solid

namespace Examples.Parts.SlottedExtrusion

/-- The outline of a quarter of the slots, cut from the square from the outside to the core. -/
def slot : List P2 := [(4, 21), (4, 15.5), (8, 15.5), (8, 12), (4, 7.5), (-4, 7.5), (-8, 12), (-8, 15.5),
    (-4, 15.5), (-4, 21)]

/-- The part. -/
def part : Res Solid := do
  let (start, legs) ← rounding [((-20, -20), 2), ((20, -20), 2), ((20, 20), 2), ((-20, 20), 2)]
  let quarter := fun (l : List P2) => l.map fun (x, y) => (-y, x)
  let slots := [slot, quarter slot, quarter (quarter slot), quarter (quarter (quarter slot))].map fun l =>
      extrude l (-1) 101
  return cuts (extrudePath start legs 0 100) (cylinder (vec 0 0 (-1)) (vec 0 0 101) 3.4 :: slots)

/-- With a cut at 45° at one end. -/
def mitred : Res Solid := do return (← part) ∩ halfSpace (vec 1 0 1) 80

/-- With a hole for a connector across its core. -/
def crossDrilled : Res Solid := do return (← part) \ cylinder (vec 0 (-21) 15) (vec 0 21 15) 3.5

end Examples.Parts.SlottedExtrusion
