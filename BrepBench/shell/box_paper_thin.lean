import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_paper_thin

/-- A box shelled to a wall 0.001 thick. -/
def solid (_ : Unit) : Res Solid := bench10.shell 0.001 top

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  let t : Surd := 1 / 1000
  a * b * c - (a - 2 * t) * (b - 2 * t) * (c - t)

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  a * b + 2 * (a + b) * c + a * b + 2 * (4999 / 500 + 3999 / 500) * (5999 / 1000)

end BrepBench.shell.box_paper_thin
