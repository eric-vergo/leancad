import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.drum_swung_partway_into_ring_sector

/-- A drum rotated halfway through a ring sector. -/
def solid (_ : Unit) : Res Solid := swungIn (0, -1 / 2) [.to (1, -1 / 2), .to (1, 1 / 2), .to (0, 1 / 2)]

def volume (_ : Unit) : Val := 80 * π / 3 - (π / 2 + π / 6 * 20)

def area (_ : Unit) : Val := 52 * π + 14

end BrepBench.swept.drum_swung_partway_into_ring_sector
