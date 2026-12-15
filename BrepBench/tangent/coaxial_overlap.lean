import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.coaxial_overlap

/-- Two equal cylinders overlapping end to end. -/
def solid (_ : Unit) : Res Solid := .ok (drill 0 0 5 0 10 ∪ drill 0 0 5 6 16)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  π * r ^ 2 * 16

def area (_ : Unit) : Val :=
  let r : Surd := 5
  2 * π * r * 16 + 2 * π * r ^ 2

end BrepBench.tangent.coaxial_overlap
