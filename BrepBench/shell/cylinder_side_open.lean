import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.cylinder_side_open

/-- A cylinder shelled open at its side into two separate disks. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 10).shell 1 fun s => s.kind = "cylinder"

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  2 * π * R ^ 2 * t

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  2 * (2 * π * R ^ 2 + 2 * π * (R * t))

end BrepBench.shell.cylinder_side_open
