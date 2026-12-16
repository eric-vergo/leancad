import BrepBench.util
open LeanKernel Solid BrepBench
open Net (pi Pt Shape Skin Frame Path rolled)

namespace BrepBench.nurbs.vault_tangent_plane

/-- A weighted barrel vault cut by the plane tangent to its crown. -/
def solid (_ : Unit) : Res Solid := do
  let vault : Spline := ⟨1, 2, #[0, 0, 1, 1], #[0, 0, 0, 1, 1, 1],
    (#[-12, 12] : Array Surd).map fun x => #[(vec x (-12) 10, 1), (vec x 0 26, 3 / 5), (vec x 12 10, 1)]⟩
  let whole := block (vec (-12) (-12) 0) (vec 12 12 26) ∩ (← vault.side o)
  return whole \ block (vec (-20) (-20) 16) (vec 20 20 30)

def volume (_ : Unit) : Val := 24 * (132 + 225 * acos √(1 - (4 / 5) ^ 2))

def area (_ : Unit) : Val := 1320 + 1170 * acos √(1 - (4 / 5) ^ 2)

end BrepBench.nurbs.vault_tangent_plane
