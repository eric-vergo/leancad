import LeanKernel

/-!
# CableGland

A round boss on a slanted face: a block with a face of 30°, and a gland bored square to it.
-/

open LeanKernel Solid

namespace Examples.Parts.CableGland

/-- The part. -/
def part : Res Solid := do
  let c := root 3 / 2
  let body ← (extrude [(0, 0), (60, 0), (60, 20), (60 - 40 * c, 40), (0, 40)] (-50) 0).upright
  let n := vec (1 / 2) 0 c
  let m := vec (60 - 20 * c) 25 30
  return (body ∪ cylinder m (m + n.smul 12) 9) \ cylinder (m - n.smul 25) (m + n.smul 13) 5

/-- With a round of 2 mm around the foot of the boss. -/
def rounded : Res Solid := do
  let c := root 3 / 2
  let fromMiddle := fun (p : P3) => p - vec (60 - 20 * c) 25 30
  (← part).filleted (fun p => let d := fromMiddle p; d.dot d == 81 && d.x / 2 + d.z * c == 0) 2

end Examples.Parts.CableGland
