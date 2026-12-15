import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.tall_frustum_sealed_below_its_opening

/-- A tall cone frustum shelled open at its narrow top, the cavity a cone sealed well below it. -/
def solid (_ : Unit) : Res Solid := (frustum o (vec 0 0 8) 7 1).shell 2 top

def volume (_ : Unit) : Val :=
  let H : Surd := 8
  let R : Surd := 7
  let r : Surd := 1
  let a : Surd := 3
  let b : Surd := 4
  π * H * (R ^ 2 + R * r + r ^ 2) / 3 - π * a ^ 2 * b / 3

def area (_ : Unit) : Val :=
  let R : Surd := 7
  let r : Surd := 1
  let s : Surd := 10
  let a : Surd := 3
  let c : Surd := 5
  π * (R ^ 2 + r ^ 2) + π * (R + r) * s + π * a ^ 2 + π * (a * c)

end BrepBench.shell.tall_frustum_sealed_below_its_opening
