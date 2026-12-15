import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_five_faces_open

/-- A box shelled open at every face but one. -/
def solid (_ : Unit) : Res Solid := bench10.shell 1 fun s => !facing (-zAxis) 0 s

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let t : Surd := 1
  a * b * t

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let t : Surd := 1
  2 * (a * b) + 2 * (a + b) * t

end BrepBench.shell.box_five_faces_open
