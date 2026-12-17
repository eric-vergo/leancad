import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.small_box_widened_a_hundredth_cut

/-- A copy a hundredth wider, minus a small square prism. -/
def solid (_ : Unit) : Res Solid :=
  let post := fun (w : Surd) => block (vec (-w / 2) (-w / 2) 0) (vec (w / 2) (w / 2) 0.0015)
  .ok (post 0.001515 \ post 0.0015)

def volume (_ : Unit) : Val :=
  let h : Surd := 3 / 2000
  let W : Surd := 303 / 200000
  let w : Surd := 3 / 2000
  h * (W ^ 2 - w ^ 2)

def area (_ : Unit) : Val :=
  let W : Surd := 303 / 200000
  let w : Surd := 3 / 2000
  let h : Surd := 3 / 2000
  2 * (W ^ 2 - w ^ 2) + 4 * h * (W + w)

end BrepBench.tangent.small_box_widened_a_hundredth_cut
