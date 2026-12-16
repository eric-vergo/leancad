import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.domed_mill_swung_partway_into_ring_sector

/-- A domed mill rotated halfway through a ring sector, out of its top. -/
def solid (_ : Unit) : Res Solid := swungIn (0, -0.8) [.arc (0, 1.2) true (1, 1.2 - root 3), .to (1, 3), .to (0, 3)]

def volume (_ : Unit) : Val :=
  -- The mill's radius and its square, over its height.
  let r := π / 3 - √3 / 2 + (√3 - 0.2)
  let r2 := 4 * (2 - √3) - (8 - 3 * √3) / 3 + (√3 - 0.2)
  80 * π / 3 - (π * r2 / 2 + π / 3 * 10 * r)

def area (_ : Unit) : Val :=
  let r := π / 3 - √3 / 2 + (√3 - 0.2)
  let side := π / 3 + √3 - 0.2
  40 * π + 16 - 2 * r - (π / 2 + 10 * π / 3) + π / 6 * 2 * 10 * side + (4 * π * (2 - √3) + 2 * π * (√3 - 0.2)) / 2

end BrepBench.swept.domed_mill_swung_partway_into_ring_sector
