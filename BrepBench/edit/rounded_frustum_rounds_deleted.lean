import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.rounded_frustum_rounds_deleted

/-- A cone frustum's two rim fillets deleted, so that its ends and its cone meet again. -/
def solid (_ : Unit) : Res Solid := do (← roundedFrustum 1.5 1.5).edited (without tori)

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

end BrepBench.edit.rounded_frustum_rounds_deleted
