import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.periodic_bspline_prism

/-- A prism on a periodic quadratic spline whose control points are a square's vertices. The spline consists of
four parabolas, from side to side. -/
def solid (_ : Unit) : Res Solid :=
  .ok (extrudePath (0, 10) [.bend (-10, 10) 1 (-10, 0), .bend (-10, -10) 1 (0, -10), .bend (10, -10) 1 (10, 0), .bend (10, 10) 1 (0, 10)] 0 10)

def volume (_ : Unit) : Val := 10 * (400 - 4 * 50 / 3)

def area (_ : Unit) : Val := 2000 / 3 + 10 * 4 * 10 * (1 + Val.log (1 + √2) * (1 / √2))

end BrepBench.geometry.periodic_bspline_prism
