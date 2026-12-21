import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.nearly_flat_ridge

/-- A nearly flat ridge, filleted with radius 180. -/
def solid (_ : Unit) : Res Solid :=
  -- The outline takes the tangent of 0.5°, rounded as `degrees` rounds it.
  ((extrude [(0, 0), (8, 0), (8, 5), (4, 5 + 4 * tanDeg 0.5), (0, 5)] 0 6).withMark (degreesExactness 0.5)).filleted
    (fun p => p.x = 4 && p.y.sign > 0) 180

def volume (_ : Unit) : Val :=
  let r : Surd := 180
  6 * (40 + 16 * tand (1/2) - r ^ 2 * (tand (1/2) - acos (cosd (1/2))))

def area (_ : Unit) : Val :=
  let r : Surd := 180
  let P : Val := 40 + 16 * tand (1/2) - r ^ 2 * (tand (1/2) - acos (cosd (1/2)))
  2 * P + 6 * (18 + 8 / cosd (1/2) - 2 * r * tand (1/2) + 2 * r * acos (cosd (1/2)))

end BrepBench.fillet.nearly_flat_ridge
