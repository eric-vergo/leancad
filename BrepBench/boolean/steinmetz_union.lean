import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.steinmetz_union

/-- The union of two crossed cylinders. -/
def solid (_ : Unit) : Res Solid := .ok (bars.1 ∪ bars.2)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let L : Surd := 30
  2 * π * r ^ 2 * L - 16 * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let L : Surd := 30
  2 * (2 * π * (r * L) + 2 * π * r ^ 2) - 16 * r ^ 2

end BrepBench.boolean.steinmetz_union
