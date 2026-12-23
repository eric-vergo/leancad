import LeanKernel

/-!
# SteppedShaft

A turned shaft of 155 mm in five steps, with a keyway with round ends and chamfered ends.
-/

open LeanKernel Solid

namespace Examples.Parts.SteppedShaft

/-- The turned shaft, along the z axis. -/
def turnedPart : Res Solid :=
  .ok (revolve [(0, 0), (9, 0), (10, 1), (10, 30), (12.5, 30), (12.5, 60), (15, 60), (15, 100), (12.5, 100),
      (12.5, 125), (10, 125),
    (10, 154), (9, 155), (0, 155)])

/-- A keyway 6 wide and 3.5 deep in the step of 20 mm, from `lo` to `hi`, with round ends. -/
def keyway (lo hi : Surd) : Solid :=
  block (vec 6.5 (-3) (lo + 3)) (vec 11 3 (hi - 3)) ∪ cylinder (vec 6.5 0 (lo + 3)) (vec 11 0 (lo + 3)) 3 ∪
    cylinder (vec 6.5 0 (hi - 3)) (vec 11 0 (hi - 3)) 3

/-- The part. -/
def part : Res Solid := do return (← turnedPart) \ keyway 4 26

/-- With rounds of 1 mm in its four shoulders. -/
def shouldersRounded : Res Solid := do
  let shoulder := fun (p : P3) => let d := p.x * p.x + p.y * p.y
    (d == 100 && (p.z == 30 || p.z == 125)) || (d == 12.5 * 12.5 && (p.z == 60 || p.z == 100))
  return (← (← turnedPart).filleted shoulder 1) \ keyway 4 26

/-- With an undercut for a grinding wheel in front of the largest step. -/
def undercut : Res Solid := do
  return (← part) \ revolve [(12, 57.5), (13, 57.5), (13, 60), (12, 60)]

end Examples.Parts.SteppedShaft
