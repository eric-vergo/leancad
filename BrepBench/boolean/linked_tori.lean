import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.linked_tori

/-- Two separate rings linked through each other. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 3 (ratio 1 2) ∪ ring (vec 3 0 0) (vec 0 1 0) 3 (ratio 1 2))

def volume (_ : Unit) : Val :=
  let R : Surd := 3
  let r : Surd := 1 / 2
  2 * 2 * π ^ 2 * (R * r ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 3
  let r : Surd := 1 / 2
  2 * 4 * π ^ 2 * (R * r)

end BrepBench.boolean.linked_tori
