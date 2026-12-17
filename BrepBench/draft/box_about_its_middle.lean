import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.box_about_its_middle

/-- A box drafted about its mid-height. -/
def solid (_ : Unit) : Res Solid := block o (vec 20 12 10) |> lean upright 5 5

def volume (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 12
  let H : Surd := 10
  let t : Surd := tand 5
  a * b * H + t ^ 2 * H ^ 3 / 3

def area (_ : Unit) : Val :=
  let a : Surd := 20
  let t : Surd := tand 5
  let H : Surd := 10
  let b : Surd := 12
  (a + t * H) * (b + t * H) + (a - t * H) * (b - t * H) + 2 * (a + b) * H / cosd 5

end BrepBench.draft.box_about_its_middle
