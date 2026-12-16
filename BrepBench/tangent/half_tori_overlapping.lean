import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.half_tori_overlapping

/-- Two half tori of one torus, overlapping in a quarter of it. -/
def solid (_ : Unit) : Res Solid :=
  .ok ((ring o zAxis 10 3 ∩ halfSpace (vec 0 0 (-1)) 0) ∪ (ring o zAxis 10 3 ∩ halfSpace (vec (-1) 0 0) 0))

def volume (_ : Unit) : Val := 135 * π ^ 2

def area (_ : Unit) : Val := 90 * π ^ 2 + 69 * π

end BrepBench.tangent.half_tori_overlapping
