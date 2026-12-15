import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.cone_tip_on_face

/-- A cone standing on its tip inside a block. -/
def solid (_ : Unit) : Res Solid := .ok (block (vec (-10) (-10) 0) (vec 10 10 10) ∪ frustum (vec 0 0 15) o 5 0)

def volume (_ : Unit) : Val :=
  let a : Surd := 10 / 3
  let b : Surd := 5
  20 * 20 * 10 + π * 5 * (a ^ 2 + a * b + b ^ 2) / 3

def area (_ : Unit) : Val :=
  let a : Surd := 10 / 3
  let b : Surd := 5
  1600 - π * a ^ 2 + π * (a + b) * √(5 ^ 2 + (b - a) ^ 2) + π * b ^ 2

end BrepBench.tangent.cone_tip_on_face
