import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.torus_hollowed

/-- A torus shelled with a closed internal cavity. -/
def solid (_ : Unit) : Res Solid := (ring o zAxis 6 2).shell 0.5 fun _ => false

def volume (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 2
  let t : Surd := 1 / 2
  2 * π ^ 2 * R * (r ^ 2 - (r - t) ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 2
  let t : Surd := 1 / 2
  4 * π ^ 2 * R * (r + (r - t))

end BrepBench.shell.torus_hollowed
