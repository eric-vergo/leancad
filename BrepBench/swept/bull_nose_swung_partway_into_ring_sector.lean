import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.bull_nose_swung_partway_into_ring_sector

/-- A bull-nose mill rotated halfway through a ring sector. -/
def solid (_ : Unit) : Res Solid :=
  swungIn (0, -1 / 2) [.to (0.7, -1 / 2), .arc (0.7, -0.2) true (1, -0.2), .to (1, 1 / 2), .to (0, 1 / 2)]

def volume (_ : Unit) : Val :=
  -- The mill's radius and its square, over its height.
  let r := 0.7 * 0.3 + π * 0.09 / 4 + 0.7
  let r2 := 0.49 * 0.3 + 2 * 0.7 * (π * 0.09 / 4) + (0.027 - 0.009) + 0.7
  80 * π / 3 - (π * r2 / 2 + π / 3 * 10 * r)

def area (_ : Unit) : Val :=
  let r := 0.7 * 0.3 + π * 0.09 / 4 + 0.7
  let side := 0.7 + 0.3 * π / 2
  let flat := fun (R : Surd) => π * R ^ 2 / 2 + 10 * π / 3 * R
  40 * π + 16 - 2 * r + flat 1 + flat 0.7 + π / 6 * 2 * 10 * side + π * 0.7 + π * 0.3 * (0.7 * π / 2 + 0.3)

end BrepBench.swept.bull_nose_swung_partway_into_ring_sector
