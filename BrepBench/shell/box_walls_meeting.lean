import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_walls_meeting

/-- A box shelled to half its width, so that the walls meet and no cavity is left. -/
def solid (_ : Unit) : Res Solid := bench10.shell 4 top

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  a * b * c

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  2 * (a * b + b * c + c * a)

end BrepBench.shell.box_walls_meeting
