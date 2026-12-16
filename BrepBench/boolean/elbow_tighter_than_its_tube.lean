import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.elbow_tighter_than_its_tube

/-- A tube turned a quarter turn about an axis that runs through it, and its two straight legs. -/
def solid (_ : Unit) : Res Solid :=
  do
    -- (About z.) What of the disc is past the axis turns on the other side, and stays within both legs: there a place `ρ` from
    -- the axis is no further than `18 + ρ` from the middle of either, as it is from the disc's own.
    let h := 2 * root 19
    return unions [(← revolvePath (0, -h) [.arc (18, 0) true (0, h)]).sector 0 1,
      cylinder (vec 18 (-40) 0) (vec 18 0 0) 20, cylinder (vec (-40) 18 0) (vec 0 18 0) 20]

def volume (_ : Unit) : Val :=
  let (r, R, L) : Surd × Surd × Surd := (20, 18, 40)
  let h := √(r ^ 2 - R ^ 2)
  let β := acos (R / r)
  2 * π * r ^ 2 * L + π / 2 * (2 * h ^ 3 / 3 + R * (π * r ^ 2 - r ^ 2 * β + R * h)) - (4 * h ^ 3 / 3 - 2 * R * (r ^ 2 * β - R * h))

def area (_ : Unit) : Val :=
  let (r, R, L) : Surd × Surd × Surd := (20, 18, 40)
  let h := √(r ^ 2 - R ^ 2)
  let β := acos (R / r)
  2 * π * r ^ 2 + 4 * π * r * L - 4 * r * (h - R * β) + π * r * (R * (π - β) + h)

end BrepBench.boolean.elbow_tighter_than_its_tube
