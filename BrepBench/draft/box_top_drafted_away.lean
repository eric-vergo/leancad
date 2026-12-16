import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.draft.box_top_drafted_away

/-- A box drafted until its top face disappears. -/
def solid (_ : Unit) : Res Solid := block o (vec 30 10 10) |> lean upright 0 30

def volume (_ : Unit) : Val :=
  let b : Surd := 10
  let a : Surd := 30
  let t : Surd := tand 30
  b ^ 2 * (3 * a - b) / (12 * t)

def area (_ : Unit) : Val :=
  let a : Surd := 30
  let b : Surd := 10
  a * b + a * b / sind 30

end BrepBench.draft.box_top_drafted_away
