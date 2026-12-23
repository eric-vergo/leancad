import LeanKernel

/-!
# UChannel

A bent U-channel of 3 mm sheet, 100 long, 50 wide and 30 high, with holes.
-/

open LeanKernel Solid

namespace Examples.Parts.UChannel

/-- The channel of a sheet `t` thick, bent with an inner radius of 3 mm. -/
def channel (t : Surd) : Res Solid := do
  let (r, R) := (3, 3 + t)
  let (start, legs) ← rounding [((0, 0), R), ((50, 0), R), ((50, 30), 0), ((50 - t, 30), 0), ((50 - t, t), r),
      ((t, t), r), ((t, 30), 0), ((0, 30), 0)]
  let body ← (extrudePath start legs (-100) 0).upright
  return cuts body [cylinder (vec 25 20 (-1)) (vec 25 20 5) 4, cylinder (vec 25 80 (-1)) (vec 25 80 5) 4,
      cylinder (vec (-1) 50 18) (vec 51 50 18) 3]

/-- The part. -/
def part : Res Solid := channel 3

/-- The part of a sheet of 2 mm. -/
def thinnerSheet : Res Solid := channel 2

/-- With the upper corners of both sides rounded by 8 mm. -/
def cornersRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 30 && (p.y == 0 || p.y == 100)) 8

end Examples.Parts.UChannel
