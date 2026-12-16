import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.periodic_bspline_ring

/-- A closed quadratic spline of four parabolas, with a square's four vertices as control points, revolved about
the z axis. -/
def solid (_ : Unit) : Res Solid :=
  let m := fun (a b : P2) => (((a.1 + b.1) / 2, (a.2 + b.2) / 2) : P2)
  let (p, q, r, s) := (((13, 3) : P2), ((7, 3) : P2), ((7, -3) : P2), ((13, -3) : P2))
  revolvePath (m p q) [.bend q 1 (m q r), .bend r 1 (m r s), .bend s 1 (m s p), .bend p 1 (m p q)]

def volume (_ : Unit) : Val := 2 * π * 10 * 30

def area (_ : Unit) : Val := 240 * π * (1 + √2 / 2 * ln (1 + √2))

end BrepBench.geometry.periodic_bspline_ring
