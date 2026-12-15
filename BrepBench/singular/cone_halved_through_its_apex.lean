import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.cone_halved_through_its_apex

/-- A cone halved through its apex. -/
def solid (_ : Unit) : Res Solid := .ok (frustum o (vec 0 0 10) 5 0 ∩ halfSpace (vec (-1) 0 0) 0)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 10
  π * r ^ 2 * h / 6

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 10
  π * r * √(r ^ 2 + h ^ 2) / 2 + π * r ^ 2 / 2 + r * h

end BrepBench.singular.cone_halved_through_its_apex
