import BrepBench.util
open LeanKernel Solid BrepBench
open Net (pi Pt Shape Skin Frame Path rolled)

namespace BrepBench.geometry.nurbs_sphere

/-- A ball bounded by a single NURBS surface with two poles. -/
def solid (_ : Unit) : Res Solid := (splineBall o).side o

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  4 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  4 * π * r ^ 2

end BrepBench.geometry.nurbs_sphere
