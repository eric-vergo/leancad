import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.bar_turned_facing_the_axis

/-- A bar whose inclined face points toward an axis, rotated about that axis right through a ring sector. -/
def solid (_ : Unit) : Res Solid :=
  -- (The face's centre line comes closest to the axis and sweeps a cone.)
    let t := tand 20
    .ok (ringPart \ revolve [(10 - t, -1), (13, -1), (13, 1), (10 + t, 1)])

def volume (_ : Unit) : Val := π / 6 * (72 + 2 / 3 * tand 20 ^ 2)

def area (_ : Unit) : Val :=
  let t := tand 20
  π / 6 * ((10 + t) ^ 2 - 64) + π / 6 * ((10 - t) ^ 2 - 64) + 8 * (π / 3) * 2 + π * 20 * (2 / cosd 20) / 6 + 2 * 4

end BrepBench.swept.bar_turned_facing_the_axis
