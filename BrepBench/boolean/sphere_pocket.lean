import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.sphere_pocket

/-- A block with a spherical pocket. -/
def solid (_ : Unit) : Res Solid := .ok (block (vec (-10) (-10) (-10)) (vec 10 10 0) \ ball o 5)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  20 * 20 * 10 - 2 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  1600 - π * r ^ 2 + 2 * π * r ^ 2

end BrepBench.boolean.sphere_pocket
