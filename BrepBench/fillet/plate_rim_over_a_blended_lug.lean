import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.plate_rim_over_a_blended_lug

/-- A plate's rim filleted past a lug that is blended into its side. -/
def solid (_ : Unit) : Res Solid :=
  do
  let plate ← drawnRound [((-40, -25), 10), ((40, -25), 10), ((40, 25), 10), ((-40, 25), 10)] 0 13
  let blended ← (plate ∪ drill 0 25 9 0 13).filleted (fun p => p.y = 25 && p.x * p.x = 81) 8
  blended.filleted (atHeight 0) 2

def volume (_ : Unit) : Val :=
  let φ := acos (8 / 17)
  let A := 3720 + 100 * π + 17 * φ
  let P := 150 + 20 * π + 34 * φ
  -- We use **Pappus's theorem** about the centroid of the section that the fillet removes from a corner.
  13 * A - (1 - π / 4) * 4 * P + 2 * π * 8 * (10 - 3 * π) / 12

def area (_ : Unit) : Val :=
  let φ := acos (8 / 17)
  let A := 3720 + 100 * π + 17 * φ
  let P := 150 + 20 * π + 34 * φ
  A + (A - 2 * P + 4 * π) + 11 * P + π * (P - 4 * π + 8)

end BrepBench.fillet.plate_rim_over_a_blended_lug
