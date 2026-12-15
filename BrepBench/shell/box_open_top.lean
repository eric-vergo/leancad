import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_open_top

/-- A box shelled with its top open. -/
def solid (_ : Unit) : Res Solid := bench10.shell 1 top

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  let t : Surd := 1
  a * b * c - (a - 2 * t) * (b - 2 * t) * (c - t)

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  a * b + 2 * (a + b) * c + (a * b - 48) + (48 + 2 * (8 + 6) * 5)

end BrepBench.shell.box_open_top
