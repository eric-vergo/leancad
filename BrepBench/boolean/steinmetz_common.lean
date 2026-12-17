import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.steinmetz_common

/-- The intersection of two crossed cylinders. -/
def solid (_ : Unit) : Res Solid := .ok (bars.1 ∩ bars.2)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  16 * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  16 * r ^ 2

end BrepBench.boolean.steinmetz_common
