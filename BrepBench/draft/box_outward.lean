import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.box_outward

/-- A box with its four sides drafted outward. -/
def solid (_ : Unit) : Res Solid := block o (vec 20 12 10) |> lean upright 0 (-5)

def volume (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 12
  let H : Surd := 10
  let t : Surd := cotd 85
  a * b * H + (a + b) * (t * H ^ 2) + 4 * t ^ 2 * H ^ 3 / 3

def area (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 12
  let t : Surd := cotd 85
  let H : Surd := 10
  a * b + (a + 2 * (t * H)) * (b + 2 * (t * H)) + (2 * (a + b) * H + 4 * (t * H ^ 2)) / sind 85

end BrepBench.draft.box_outward
