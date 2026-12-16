import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.drill_swung_partway_into_ring_sector

/-- A drill rotated halfway through a ring sector, out of its top. -/
def solid (_ : Unit) : Res Solid := swungIn (0, -0.8) [.to (1, -0.8 + cotd 59), .to (1, 3), .to (0, 3)]

def volume (_ : Unit) : Val :=
  -- The drill's radius and its square, over its height.
  let r := cotd 59 / 2 + (1.8 - cotd 59)
  let r2 := cotd 59 / 3 + (1.8 - cotd 59)
  80 * π / 3 - (π * r2 / 2 + π / 3 * 10 * r)

def area (_ : Unit) : Val :=
  let r := cotd 59 / 2 + (1.8 - cotd 59)
  let side := 1 / sind 59 + 1.8 - cotd 59
  40 * π + 16 - 2 * r - (π / 2 + 10 * π / 3) + π / 6 * 2 * 10 * side + (π / sind 59 + 2 * π * (1.8 - cotd 59)) / 2

end BrepBench.swept.drill_swung_partway_into_ring_sector
