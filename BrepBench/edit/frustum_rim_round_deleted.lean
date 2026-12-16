import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.frustum_rim_round_deleted

/-- A cone frustum's top rim fillet deleted, so that the top and the cone meet again. -/
def solid (_ : Unit) : Res Solid := do (← roundedFrustum 0 1).edited (without tori)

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

end BrepBench.edit.frustum_rim_round_deleted
