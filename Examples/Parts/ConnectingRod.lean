import LeanKernel

/-!
# ConnectingRod

A connecting rod: a large and a small eye joined by a web that narrows, thinner than the eyes.
-/

open LeanKernel Solid

namespace Examples.Parts.ConnectingRod

/-- The part. -/
def part : Res Solid := do
  let eyes := cylinder (vec 0 0 (-10)) (vec 0 0 10) 28 ∪ cylinder (vec 120 0 (-10)) (vec 120 0 10) 16
  let web := extrude [(0, -20), (120, -12), (120, 12), (0, 20)] (-6) 6
  return cuts (eyes ∪ web) [cylinder (vec 0 0 (-11)) (vec 0 0 11) 20, cylinder (vec 120 0 (-11)) (vec 120 0 11) 10]

/-- With a pocket 3 mm deep in both sides of the web. -/
def pocketed : Res Solid := do
  let (start, legs) ← rounding [((36, -10), 3), ((96, -7), 3), ((96, 7), 3), ((36, 10), 3)]
  return cuts (← part) [extrudePath start legs 3 7, extrudePath start legs (-7) (-3)]

/-- With rounds of 5 mm where the web runs into the eyes. -/
def rounded : Res Solid := do
  (← part).filleted (fun p => p.z == 0) 5

end Examples.Parts.ConnectingRod
