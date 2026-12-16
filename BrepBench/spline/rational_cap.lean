import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.spline.rational_cap

-- The curve is the arc of the circle of radius 10 about the origin.
/-- A spherical cap revolved from a rational quadratic arc. -/
def solid (_ : Unit) : Res Solid := revolvePath (0, -5) [.to (5 * root 3, -5), .arc (0, 0) true (0, 10)]

def volume (_ : Unit) : Val :=
  let h : Surd := 15
  let R : Surd := 10
  π * h ^ 2 * (3 * R - h) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let h : Surd := 15
  2 * π * (R * h) + π * (5 * √3) ^ 2

end BrepBench.spline.rational_cap
