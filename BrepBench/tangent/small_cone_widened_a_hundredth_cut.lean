import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.small_cone_widened_a_hundredth_cut

/-- A copy a hundredth wider, minus a small cone. -/
def solid (_ : Unit) : Res Solid := .ok (frustum o (vec 0 0 0.0015) 0.0007575 0 \ frustum o (vec 0 0 0.0015) 0.00075 0)

def volume (_ : Unit) : Val :=
  let h : Surd := 3 / 2000
  let R : Surd := 303 / 400000
  let r : Surd := 3 / 4000
  π * h * (R ^ 2 - r ^ 2) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 303 / 400000
  let r : Surd := 3 / 4000
  let h : Surd := 3 / 2000
  π * (R ^ 2 - r ^ 2) + π * r * √(r ^ 2 + h ^ 2) + π * R * √(R ^ 2 + h ^ 2)

end BrepBench.tangent.small_cone_widened_a_hundredth_cut
