import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.frustum_open_at_both_ends_closing_below_its_top

/-- A cone frustum shelled open at both ends, the cavity closing to a point below its top. -/
def solid (_ : Unit) : Res Solid := (frustum o (vec 0 0 4) 6 3).shell 2.7 fun s => s.kind = "plane"

def volume (_ : Unit) : Val :=
  let H : Surd := 4
  let R : Surd := 6
  let r : Surd := 3
  let a : Surd := 21 / 8
  let b : Surd := 7 / 2
  π * H * (R ^ 2 + R * r + r ^ 2) / 3 - π * a ^ 2 * b / 3

def area (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 3
  let s : Surd := 5
  let a : Surd := 21 / 8
  let c : Surd := 35 / 8
  π * (R + r) * s + π * (R ^ 2 - a ^ 2) + π * r ^ 2 + π * (a * c)

end BrepBench.shell.frustum_open_at_both_ends_closing_below_its_top
