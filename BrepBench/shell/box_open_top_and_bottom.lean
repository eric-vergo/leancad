import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_open_top_and_bottom

/-- A box shelled open at two opposite faces. -/
def solid (_ : Unit) : Res Solid := bench10.shell 1 fun s => top s || facing (-zAxis) 0 s

def volume (_ : Unit) : Val :=
  let c : Surd := 6
  let a : Surd := 10
  let b : Surd := 8
  let t : Surd := 1
  c * (a * b - (a - 2 * t) * (b - 2 * t))

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  2 * (a + b) * c + 2 * (8 + 6) * c + 2 * 32

end BrepBench.shell.box_open_top_and_bottom
