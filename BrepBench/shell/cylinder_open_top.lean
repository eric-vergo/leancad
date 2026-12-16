import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.cylinder_open_top

/-- A cylinder shelled with its top open into a cup. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 10).shell 1 fun s => s.kind = "plane" && !facing (-zAxis) 0 s

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := 10
  let t : Surd := 1
  π * R ^ 2 * h - π * (R - t) ^ 2 * (h - t)

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := 10
  let t : Surd := 1
  2 * π * (R * h) + π * R ^ 2 + 2 * π * (R - t) * (h - t) + π * (R - t) ^ 2 + π * (R ^ 2 - (R - t) ^ 2)

end BrepBench.shell.cylinder_open_top
