import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.small_cylinder_widened_a_hundredth_cut

/-- A copy a hundredth wider, minus a small cylinder. -/
def solid (_ : Unit) : Res Solid := .ok (smallPost 0 0.0007575 0 \ smallPost 0 0.00075 0)

def volume (_ : Unit) : Val :=
  let h : Surd := 3 / 2000
  let R : Surd := 303 / 400000
  let r : Surd := 3 / 4000
  π * h * (R ^ 2 - r ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 303 / 400000
  let r : Surd := 3 / 4000
  let h : Surd := 3 / 2000
  2 * π * (R ^ 2 - r ^ 2) + 2 * π * h * (r + R)

end BrepBench.tangent.small_cylinder_widened_a_hundredth_cut
