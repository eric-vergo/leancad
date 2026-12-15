import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.frustum_too_thick_to_hollow

/-- A cone frustum shelled open at its top, so thick that nothing is hollowed. -/
def solid (_ : Unit) : Res Solid := (frustum o (vec 0 0 4) 6 3).shell 3.5 top

def volume (_ : Unit) : Val :=
  let H : Surd := 4
  let R : Surd := 6
  let r : Surd := 3
  π * H * (R ^ 2 + R * r + r ^ 2) / 3

def area (_ : Unit) : Val := 90 * π

end BrepBench.shell.frustum_too_thick_to_hollow
