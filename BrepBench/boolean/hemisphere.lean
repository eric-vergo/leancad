import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.hemisphere

/-- A hemisphere. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 ∩ halfSpace (vec 0 0 (-1)) 0)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  2 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  2 * π * r ^ 2 + π * r ^ 2

end BrepBench.boolean.hemisphere
