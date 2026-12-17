import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.pin_swung_through_ring_sector

/-- A pin pointing radially out from an axis, rotated about that axis right through a ring sector. -/
def solid (_ : Unit) : Res Solid :=
  -- It sweeps the slab of its thickness, out to the sphere through the corners of its far end, across the whole
  -- sector, since it starts and ends clear of it.
    .ok (ringPart \ (block (vec (-13) (-13) (-1 / 2)) (vec 13 13 (1 / 2)) ∩ prim [(.sphere o (11 * 11 + 1 / 4), false)] (some ⟨(-12, -12, -12), (12, 12, 12)⟩)))

def volume (_ : Unit) : Val := π / 3 * 80 - π / 6 * (57.25 - 1 / 12)

def area (_ : Unit) : Val :=
  let R := √(121.25 : Surd)
  -- There are two openings, each of area $\int (\sqrt{R^2 - z^2} - 8)\,dz$ over $|z| \le 1/2$.
  let opening := (√(121 : Surd) / 2 + R ^ 2 * asin (1 / (2 * R))) - 8
  40 * π + 16 - 8 * π / 3 - 2 * opening + 2 * (π / 6 * (11 ^ 2 - 8 ^ 2)) + 2 * π * R / 6

end BrepBench.swept.pin_swung_through_ring_sector
