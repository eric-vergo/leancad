import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_open_top_outward_sharp

/-- A box shelled outward with its top open, its edges kept sharp. -/
def solid (_ : Unit) : Res Solid := do return (← bench10.sharply 1 top) \ bench10

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let t : Surd := 1
  let b : Surd := 8
  let c : Surd := 6
  (a + 2 * t) * (b + 2 * t) * (c + t) - a * b * c

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  12 * 10 + 2 * 22 * 7 + (a * b + 2 * (a + b) * c) + (12 * 10 - a * b)

end BrepBench.shell.box_open_top_outward_sharp
