import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.sphere_lens

/-- A lens: the intersection of two spheres. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 ∩ ball (vec 6 0 0) 5)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let d : Surd := 6
  π * (4 * r + d) * (2 * r - d) ^ 2 / 12

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let d : Surd := 6
  2 * 2 * π * r * (r - d / 2)

end BrepBench.boolean.sphere_lens
