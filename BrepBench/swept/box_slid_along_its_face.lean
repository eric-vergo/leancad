import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.box_slid_along_its_face

/-- A box slid in the plane of its faces. -/
def solid (_ : Unit) : Res Solid := .ok (slidHull (Solid.corners o (vec 10 6 4)) (vec 8 5 0))

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 6
  let c : Surd := 4
  (a * b + 5 * a + 8 * b) * c

def area (_ : Unit) : Val := 444 + 8 * √89

end BrepBench.swept.box_slid_along_its_face
