import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.frustum_rim_bevel_deleted

/-- A cone frustum's top rim chamfer deleted, so that the top and the cone meet again. -/
def solid (_ : Unit) : Res Solid :=
  (revolve [(0, 0), (6, 0), (3.5, 5), (2, 6), (0, 6)]).edited (without fun s => match s with | .cone _ _ k2 => k2 ≠ ratio 1 4 | _ => false)

def volume (_ : Unit) : Val :=
  let h : Surd := 6
  let R : Surd := 6
  let r : Surd := 3
  π * h * (R ^ 2 + R * r + r ^ 2) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 3
  let h : Surd := 6
  π * (R ^ 2 + r ^ 2) + π * (R + r) * √((R - r) ^ 2 + h ^ 2)

end BrepBench.edit.frustum_rim_bevel_deleted
