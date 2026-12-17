import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.cone_open_base

/-- A cone shelled open at its base, its apex moved inward. -/
def solid (_ : Unit) : Res Solid := (frustum o (vec 0 0 8) 6 0).shell 1 (facing (-zAxis) 0)

def volume (_ : Unit) : Val :=
  let R : Surd := 6
  let H : Surd := 8
  let r : Surd := 19 / 4
  let h : Surd := 19 / 3
  π * (R ^ 2 * H - r ^ 2 * h) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 19 / 4
  π * R * 10 + π * r * 95 / 12 + π * (R ^ 2 - r ^ 2)

end BrepBench.shell.cone_open_base
