import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.plate_full_round

/-- A plate with every edge filleted to half its thickness. -/
def solid (_ : Unit) : Res Solid := (block o (vec 40 30 6)).filleted (fun _ => true) 3

def volume (_ : Unit) : Val :=
  let r : Surd := 3
  2 * r * 34 * 24 + π * r ^ 2 / 2 * 2 * (34 + 24) + 4 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 3
  2 * 34 * 24 + π * r * 2 * (34 + 24) + 4 * π * r ^ 2

end BrepBench.fillet.plate_full_round
