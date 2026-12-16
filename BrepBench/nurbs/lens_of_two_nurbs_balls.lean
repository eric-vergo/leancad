import BrepBench.util
open LeanKernel Solid BrepBench
open Net (pi Pt Shape Skin Frame Path rolled)

namespace BrepBench.nurbs.lens_of_two_nurbs_balls

/-- The lens-shaped intersection of two NURBS balls. -/
def solid (_ : Unit) : Res Solid := do
  let (a, b) := (vec (-3) 0 0, vec 3 0 0)
  return (← (splineBall a).side a) ∩ (← (splineBall b).side b)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let c : Surd := R - 3
  2 * π * c ^ 2 * (3 * R - c) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let c : Surd := R - 3
  2 * 2 * π * (R * c)

end BrepBench.nurbs.lens_of_two_nurbs_balls
