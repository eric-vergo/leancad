import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_hairline_cavity

/-- A box shelled nearly to half its width, leaving a cavity 0.02 wide. -/
def solid (_ : Unit) : Res Solid := bench10.shell 3.99 top

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  let t : Surd := 399 / 100
  a * b * c - (a - 2 * t) * (b - 2 * t) * (c - t)

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  a * b + 2 * (a + b) * c + a * b + 2 * (101 / 50 + 1 / 50) * (201 / 100)

end BrepBench.shell.box_hairline_cavity
