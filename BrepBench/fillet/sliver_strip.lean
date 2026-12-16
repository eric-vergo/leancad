import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.sliver_strip

/-- A plate with a sliver of side face left between two fillets. -/
def solid (_ : Unit) : Res Solid := (block o (vec 20 10 2)).filleted (fun p => p.y = 10 && (p.z = 0 || p.z = 2)) 0.9999

def volume (_ : Unit) : Val :=
  let r : Surd := 9999 / 10000
  20 * (10 * 2 - 2 * (1 - π / 4) * r ^ 2)

def area (_ : Unit) : Val :=
  let r : Surd := 9999 / 10000
  2 * 20 * (10 - r) + 20 * (2 - 2 * r) + 20 * 2 + 2 * (20 - 2 * (1 - π / 4) * r ^ 2) + 2 * (π / 2) * r * 20

end BrepBench.fillet.sliver_strip
