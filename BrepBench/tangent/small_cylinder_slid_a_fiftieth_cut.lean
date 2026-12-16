import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.small_cylinder_slid_a_fiftieth_cut

/-- A small cylinder minus a copy shifted sideways a fiftieth of its radius. -/
def solid (_ : Unit) : Res Solid := .ok (smallPost 0 0.00075 0 \ smallPost 0.000015 0.00075 0)

def volume (_ : Unit) : Val :=
  let h : Surd := 3 / 2000
  let r : Surd := 3 / 4000
  let d : Surd := 3 / 200000
  let L : Val := 2 * r ^ 2 * acos (d / (2 * r)) - d / 2 * √(4 * r ^ 2 - d ^ 2)
  h * (π * r ^ 2 - L)

def area (_ : Unit) : Val :=
  let r : Surd := 3 / 4000
  let d : Surd := 3 / 200000
  let L : Val := 2 * r ^ 2 * acos (d / (2 * r)) - d / 2 * √(4 * r ^ 2 - d ^ 2)
  let h : Surd := 3 / 2000
  2 * (π * r ^ 2 - L) + 2 * π * (r * h)

end BrepBench.tangent.small_cylinder_slid_a_fiftieth_cut
