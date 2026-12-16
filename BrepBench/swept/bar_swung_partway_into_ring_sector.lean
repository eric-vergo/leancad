import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.bar_swung_partway_into_ring_sector

/-- A small bar swung half way through a ring's part. -/
def solid (_ : Unit) : Res Solid :=
  do return ringPart \ (← (block (vec 10 (-0.5) (-0.6)) (vec 11 0.5 0.6)).turn o (vec 0 0 1) (degrees (-140)) (degrees 30))

def volume (_ : Unit) : Val :=
  let R := √(121.25 : Surd)
  -- How far from its middle plane the bar reaches, at each distance: by its inner face first, and then by its side.
  let m := √(100.25 : Surd)
  let first := m ^ 2 * acos (10 / m) / 2 - 10 * (1 / 2) / 2
  let side := fun (x h : Surd) => x ^ 2 * asin (1 / 2 / x) / 2 + 1 / 2 * h / 2
  let I := first + (side R 11 - side m 10) + π / 6 * (R ^ 2 - 10 ^ 2) / 2
  80 * π / 3 - 1.2 * I

def area (_ : Unit) : Val :=
  let R := √(121.25 : Surd)
  -- How far from its middle plane the bar reaches, at each distance: by its inner face first, and then by its side.
  let m := √(100.25 : Surd)
  let first := m ^ 2 * acos (10 / m) / 2 - 10 * (1 / 2) / 2
  let side := fun (x h : Surd) => x ^ 2 * asin (1 / 2 / x) / 2 + 1 / 2 * h / 2
  let I := first + (side R 11 - side m 10) + π / 6 * (R ^ 2 - 10 ^ 2) / 2
  40 * π + 16 - 1.2 * (R - 10) + 2 * I + 1.2 * (10 * π / 6 + R * (π / 6 + asin (0.5 / R)) + 0.5 + 1)

end BrepBench.swept.bar_swung_partway_into_ring_sector
