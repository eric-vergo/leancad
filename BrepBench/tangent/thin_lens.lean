import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.thin_lens

/-- A lens a millionth thick. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 ∩ ball (vec 9.999999 0 0) 5)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let d : Surd := 9999999 / 1000000
  π * (4 * r + d) * (2 * r - d) ^ 2 / 12

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let d : Surd := 9999999 / 1000000
  2 * 2 * π * r * (r - d / 2)

end BrepBench.tangent.thin_lens
