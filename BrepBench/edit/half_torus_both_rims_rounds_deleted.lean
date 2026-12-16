import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.half_torus_both_rims_rounds_deleted

/-- A half torus's rim fillets deleted, so that the flat face and the torus meet again inside and out. -/
def solid (_ : Unit) : Res Solid := do (← halfRing true).edited (without (smallTori 0.5))

def volume (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 2
  π ^ 2 * (R * r ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 2
  2 * π ^ 2 * (R * r) + π * ((R + r) ^ 2 - (R - r) ^ 2)

end BrepBench.edit.half_torus_both_rims_rounds_deleted
