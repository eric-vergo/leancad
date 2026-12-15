import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.cylinder_hoof

/-- A hoof cut from a cylinder through a diameter of its base. -/
def solid (_ : Unit) : Res Solid :=
  let (c, s) := degrees 30
  .ok (drill 0 0 5 (-1) 10 ∩ halfSpace (vec 0 0 (-1)) 0 ∩ halfSpace (vec (-s) 0 c) 0)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  2 * r ^ 3 * tand 30 / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  2 * r ^ 2 * tand 30 + π * r ^ 2 / 2 + π * r ^ 2 / (2 * cosd 30)

end BrepBench.singular.cylinder_hoof
