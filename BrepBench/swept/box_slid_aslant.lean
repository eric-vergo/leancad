import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.box_slid_aslant

/-- A box slid obliquely. -/
def solid (_ : Unit) : Res Solid := .ok (slidHull (Solid.corners o (vec 10 6 4)) (vec 8 5 3))

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 6
  let c : Surd := 4
  a * b * c + 8 * (b * c) + 5 * (c * a) + 3 * (a * b)

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 6
  let c : Surd := 4
  2 * (a * b + b * c + c * a) + 2 * (a * √(5 ^ 2 + 3 ^ 2) + b * √(8 ^ 2 + 3 ^ 2) + c * √(8 ^ 2 + 5 ^ 2))

end BrepBench.swept.box_slid_aslant
