import LeanKernel

/-!
# Cup

A drawn cup of 60 mm, 70 high, with a wall of 2 mm, a round floor edge and a rolled rim.
-/

open LeanKernel Solid

namespace Examples.Parts.Cup

/-- The cup with a wall `t` thick. -/
def cup (t : Surd) : Res Solid := do
  let (start, legs) ← rounding [((0, 0), 0), ((30, 0), 8), ((30, 70), 0), ((0, 70), 0)]
  (← revolvePath start legs).hollowed t (facing (vec 0 0 1) 70)

/-- The part. -/
def part : Res Solid := do return (← cup 2) ∪ (ring (vec 0 0 70) (vec 0 0 1) 30 2
    \ cylinder (vec 0 0 60) (vec 0 0 80) 28)

/-- The part with a wall of 1 mm. -/
def thinnerWall : Res Solid := cup 1

/-- With a handle: half a ring beside it. -/
def handled : Res Solid := do
  let handle := ring (vec 29 0 38) (vec 0 1 0) 18 4 \ cylinder (vec 0 0 0) (vec 0 0 80) 29
  return (← cup 2) ∪ handle

end Examples.Parts.Cup
