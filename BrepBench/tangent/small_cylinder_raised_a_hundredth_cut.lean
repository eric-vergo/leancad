import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.small_cylinder_raised_a_hundredth_cut

/-- A small cylinder minus a copy raised a hundredth of its height. -/
def solid (_ : Unit) : Res Solid := .ok (smallPost 0 0.00075 0 \ smallPost 0 0.00075 0.000015)

def volume (_ : Unit) : Val :=
  let r : Surd := 3 / 4000
  let t : Surd := 3 / 200000
  π * r ^ 2 * t

def area (_ : Unit) : Val :=
  let r : Surd := 3 / 4000
  let t : Surd := 3 / 200000
  2 * π * r ^ 2 + 2 * π * (r * t)

end BrepBench.tangent.small_cylinder_raised_a_hundredth_cut
