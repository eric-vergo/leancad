import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.hole_waist

/-- A hole whose two rim fillets meet at its waist. -/
def solid (_ : Unit) : Res Solid :=
  (block (vec (-10) (-10) 0) (vec 10 10 2) \ drill 0 0 3 (-1) 3).filleted (fun p => p.x * p.x + p.y * p.y = 9) 1

def volume (_ : Unit) : Val :=
  let r : Surd := 1
  20 ^ 2 * 2 - π * 3 ^ 2 * 2 - 2 * 2 * π * r ^ 2 * ((1 - π / 4) * 3 + r * (10 - 3 * π) / 12)

def area (_ : Unit) : Val := 960 - 36 * π + 8 * π ^ 2

end BrepBench.fillet.hole_waist
