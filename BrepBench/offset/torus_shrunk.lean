import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.torus_shrunk

/-- A torus offset inward by 1.5. -/
def solid (_ : Unit) : Res Solid := (ring o zAxis 10 3).sharply (-1.5) fun _ => false

def volume (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 3
  let d : Surd := 3 / 2
  2 * π ^ 2 * R * (r - d) ^ 2

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let r : Surd := 3
  let d : Surd := 3 / 2
  4 * π ^ 2 * R * (r - d)

end BrepBench.offset.torus_shrunk
