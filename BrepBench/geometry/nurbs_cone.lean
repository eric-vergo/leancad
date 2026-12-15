import BrepBench.util
open LeanKernel Solid BrepBench
open Net (pi Pt Shape Skin Frame Path rolled)

namespace BrepBench.geometry.nurbs_cone

/-- A cone bounded by a NURBS surface with a pole. -/
def solid (_ : Unit) : Res Solid := do
  let wall := turnedSpline o 1 #[0, 0, 1, 1] #[((5, 0), 1), ((0, 10), 1)]
  return block (vec (-6) (-6) 0) (vec 6 6 11) ∩ (← wall.side (vec 0 0 5))

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 10
  π * r ^ 2 * h / 3

def area (_ : Unit) : Val := 25 * π + 25 * √5 * π

end BrepBench.geometry.nurbs_cone
