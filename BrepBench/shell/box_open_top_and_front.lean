import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_open_top_and_front

/-- A box shelled open at two faces that share an edge. -/
def solid (_ : Unit) : Res Solid := bench10.shell 1 fun s => top s || facing (vec 0 (-1) 0) 0 s

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  let t : Surd := 1
  a * b * c - (a - 2 * t) * (b - t) * (c - t)

def area (_ : Unit) : Val := 236 + 166 + 24 + 20

end BrepBench.shell.box_open_top_and_front
