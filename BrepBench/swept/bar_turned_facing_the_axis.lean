import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.bar_turned_facing_the_axis

/-- A bar whose inclined face points toward an axis, rotated about that axis right through a ring sector. -/
def solid (_ : Unit) : Res Solid :=
  do
    -- The bar is tilted by the cosine and sine of 20°, rounded as `degrees` rounds them.
    let bar ← (block (vec 0 (-2) (-3)) (vec 3 2 3)).placed (vec 10 0 0) (vec (cosd 20) 0 (-(sind 20))) (vec 0 1 0) (vec (sind 20) 0 (cosd 20))
    let bar := bar.withMark (degreesExactness 20)
    return ringPart \ (← bar.turnBy o (vec 0 0 1) (Angle.ofDegrees (-140)) (Angle.ofDegrees 140))

def volume (_ : Unit) : Val := π / 6 * (72 + 2 / 3 * tand 20 ^ 2)

def area (_ : Unit) : Val :=
  let t := tand 20
  π / 6 * ((10 + t) ^ 2 - 64) + π / 6 * ((10 - t) ^ 2 - 64) + 8 * (π / 3) * 2 + π * 20 * (2 / cosd 20) / 6 + 2 * 4

end BrepBench.swept.bar_turned_facing_the_axis
