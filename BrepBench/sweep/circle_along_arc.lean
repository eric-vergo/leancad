import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.sweep.circle_along_arc

/-- A circle swept along an arc. -/
def solid (_ : Unit) : Res Solid := .ok ((ring o zAxis 10 2).sector 0 1)

def volume (_ : Unit) : Val :=
  let r : Surd := 2
  let R : Surd := 10
  π * r ^ 2 * (π * R / 2)

def area (_ : Unit) : Val :=
  let r : Surd := 2
  let R : Surd := 10
  2 * π * r * (π * R / 2) + 2 * π * r ^ 2

end BrepBench.sweep.circle_along_arc
