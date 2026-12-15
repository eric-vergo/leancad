import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.wedge_a_millionth_steep

/-- A wedge a millionth steep. -/
def solid (_ : Unit) : Res Solid := .ok (block (vec (-5) (-5) (-10)) (vec 5 5 0) ∩ halfSpace (vec 0 1e-6 (-1)) 0)

def volume (_ : Unit) : Val :=
  let s : Surd := 1 / 1000000
  10 * 5 * 5 * s / 2

def area (_ : Unit) : Val :=
  let s : Surd := 1 / 1000000
  50 + 50 * √(1 + s ^ 2) + 10 * 5 * s + 2 * (5 * 5 * s / 2)

end BrepBench.tangent.wedge_a_millionth_steep
