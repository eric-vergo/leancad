import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.frustum_sealed_below_its_opening

/-- A cone frustum shelled open at its top, the cavity closing to a point below it. -/
def solid (_ : Unit) : Res Solid := (frustum o (vec 0 0 4) 6 3).shell 2.7 top

def volume (_ : Unit) : Val :=
  let H : Surd := 4
  let R : Surd := 6
  let r : Surd := 3
  let a : Surd := 3 / 5
  let b : Surd := 4 / 5
  π * H * (R ^ 2 + R * r + r ^ 2) / 3 - π * a ^ 2 * b / 3

def area (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 3
  let s : Surd := 5
  let a : Surd := 3 / 5
  let c : Surd := 1
  π * (R ^ 2 + r ^ 2) + π * (R + r) * s + π * a ^ 2 + π * (a * c)

end BrepBench.shell.frustum_sealed_below_its_opening
