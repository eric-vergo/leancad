import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.half_drum_swung_partway_into_ring_sector

/-- Half a drum rotated into a ring sector, its flat face leading. -/
def solid (_ : Unit) : Res Solid :=
  -- Led by its flat face, it sweeps the ring that its section turns through, from before the sector to where that
  -- face stops, at 30°.
    .ok (ringPart \ (revolve [(9, -1 / 2), (11, -1 / 2), (11, 1 / 2), (9, 1 / 2)]).sector (cosd 30) (sind 30))

def volume (_ : Unit) : Val := 80 * π / 3 - π / 6 * (11 ^ 2 - 9 ^ 2) / 2

def area (_ : Unit) : Val := 40 * π + 16 - 2 + 2 * (10 * π / 3) + π / 6 * (9 + 11) + 2

end BrepBench.swept.half_drum_swung_partway_into_ring_sector
