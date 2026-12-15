import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.sphere_hollowed

/-- A ball hollowed, its cavity closed. -/
def solid (_ : Unit) : Res Solid := (ball o 5).shell 1 fun _ => false

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  4 * π * (R ^ 3 - (R - t) ^ 3) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  4 * π * (R ^ 2 + (R - t) ^ 2)

end BrepBench.shell.sphere_hollowed
