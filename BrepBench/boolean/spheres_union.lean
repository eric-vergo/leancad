import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.spheres_union

/-- The union of two overlapping spheres. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 ∪ ball (vec 6 0 0) 5)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let d : Surd := 6
  let h : Surd := r - d / 2
  2 * 4 * π * r ^ 3 / 3 - 2 * π * h ^ 2 * (3 * r - h) / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let d : Surd := 6
  2 * 4 * π * r ^ 2 - 2 * 2 * π * r * (r - d / 2)

end BrepBench.boolean.spheres_union
