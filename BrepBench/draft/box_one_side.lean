import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.box_one_side

/-- A box with one side drafted. -/
def solid (_ : Unit) : Res Solid := block o (vec 20 12 10) |> lean (facing (vec 1 0 0) 20) 0 10

def volume (_ : Unit) : Val :=
  let b : Surd := 12
  let a : Surd := 20
  let H : Surd := 10
  let t : Surd := tand 10
  b * (a * H - t * H ^ 2 / 2)

def area (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 12
  let t : Surd := tand 10
  let H : Surd := 10
  a * b + b * (a - t * H) + 2 * (a * H - t * H ^ 2 / 2) + b * H + b * H / cosd 10

end BrepBench.draft.box_one_side
