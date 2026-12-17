import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.elbow_tighter_than_its_tube

/-- A tube revolved a quarter turn about an axis that passes through it, plus its two straight legs. -/
def solid (_ : Unit) : Res Solid :=
  do
    -- We revolve about z. The part of the disc beyond the axis sweeps round on the other side and stays inside both
    -- legs. There a point `ρ` from the axis is at most `18 + ρ` from either leg's axis, as it is from the disc's own
    -- centre.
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
