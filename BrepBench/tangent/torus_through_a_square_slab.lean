import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.torus_through_a_square_slab

/-- A torus through a square slab, tangent to its four sides. -/
def solid (_ : Unit) : Res Solid := .ok (ring o zAxis 10 3 ∪ block (vec (-13) (-13) (-1)) (vec 13 13 1))

def volume (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 3
  let c : Surd := 1
  26 ^ 2 * 2 + 2 * π ^ 2 * (R * r ^ 2) - 4 * π * R * (c * √(r ^ 2 - c ^ 2) + r ^ 2 * acos √(1 - (c / r) ^ 2))

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 3
  let c : Surd := 1
  2 * 26 ^ 2 + 4 * 26 * 2 - 2 * 4 * π * R * √(r ^ 2 - c ^ 2) + 4 * π ^ 2 * (R * r) - 8 * π * (R * r) * acos √(1 - (c / r) ^ 2)

end BrepBench.tangent.torus_through_a_square_slab
