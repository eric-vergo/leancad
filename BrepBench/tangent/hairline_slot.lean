import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.hairline_slot

/-- A cube with a hairline saw cut. -/
def solid (_ : Unit) : Res Solid := .ok (cube 10 \ block (vec 5 (-1) 5) (vec 5.000001 11 11))

def volume (_ : Unit) : Val :=
  let w : Surd := 1 / 1000000
  10 ^ 3 - w * 10 * 5

def area (_ : Unit) : Val :=
  let w : Surd := 1 / 1000000
  6 * 10 ^ 2 + 2 * 10 * 5 - 2 * 5 * w

end BrepBench.tangent.hairline_slot
