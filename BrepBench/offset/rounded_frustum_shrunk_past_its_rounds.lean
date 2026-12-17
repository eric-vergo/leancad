import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.rounded_frustum_shrunk_past_its_rounds

/-- A filleted cone frustum offset inward past its fillets' radius. -/
def solid (_ : Unit) : Res Solid := do (← roundedFrustum 1.5 1.5).shrunk 2

def volume (_ : Unit) : Val :=
  let d : Surd := 2
  let h : Surd := 6 - 2 * d
  let a : Surd := (12 - d * √5 - d) / 2
  let b : Surd := (12 - d * √5 - (6 - d)) / 2
  π * h * (a ^ 2 + a * b + b ^ 2) / 3

def area (_ : Unit) : Val :=
  let d : Surd := 2
  let a : Surd := (12 - d * √5 - d) / 2
  let b : Surd := (12 - d * √5 - (6 - d)) / 2
  let h : Surd := 6 - 2 * d
  π * a ^ 2 + π * b ^ 2 + π * (a + b) * √((a - b) ^ 2 + h ^ 2)

end BrepBench.offset.rounded_frustum_shrunk_past_its_rounds
