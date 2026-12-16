import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.paraboloid_tip_on_face

/-- A paraboloid's tip on a block's face. -/
def solid (_ : Unit) : Res Solid := .ok (block (vec (-10) (-10) 0) (vec 10 10 10) ∪ quadric 0 8 0 0 12.5)

def volume (_ : Unit) : Val := 4000 + 225 * π

def area (_ : Unit) : Val := 1600 - 80 * π + 100 * π + 4 * π / 3 * (29 * √29 - 48 * √6)

end BrepBench.tangent.paraboloid_tip_on_face
