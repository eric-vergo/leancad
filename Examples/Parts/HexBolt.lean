import LeanKernel

/-!
# HexBolt

A hex bolt M12 by 50, without its thread.
-/

open LeanKernel Solid

namespace Examples.Parts.HexBolt

/-- The part. -/
def part : Res Solid := do
  let d := 18 / root 3
  let t := 1 / root 3
  let hex := extrude [(d, 0), (d / 2, 9), (-d / 2, 9), (-d, 0), (-d / 2, -9), (d / 2, -9)] 0 7.5
  let head := hex ∩ revolve [(0, 0), (12, 0), (12, 7.5 - 3.5 * t), (8.5, 7.5), (0, 7.5)]
  return head ∪ (← (cylinder (vec 0 0 (-50)) (vec 0 0 0) 6).bevelled (fun p => p.z == -50) (fun _ =>
      true) (.two 1 1))

/-- With a round of 0.6 mm under its head. -/
def underheadRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 0 && p.x * p.x + p.y * p.y == 36) 0.6

end Examples.Parts.HexBolt
