import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.box_hollowed

/-- A box shelled with a closed internal cavity. -/
def solid (_ : Unit) : Res Solid := bench10.shell 1 fun _ => false

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  let t : Surd := 1
  a * b * c - (a - 2 * t) * (b - 2 * t) * (c - 2 * t)

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 8
  let c : Surd := 6
  2 * (a * b + b * c + c * a) + 2 * (8 * 6 + 6 * 4 + 4 * 8)

end BrepBench.shell.box_hollowed
