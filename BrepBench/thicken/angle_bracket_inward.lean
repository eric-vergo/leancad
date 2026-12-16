import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.angle_bracket_inward

/-- A creased sheet thickened on the inside of its crease, the offset faces crossing. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened bracket 0 1

def volume (_ : Unit) : Val :=
  let w : Surd := 8
  let l : Surd := 10
  let t : Surd := 1
  w * (2 * (l * t) - t ^ 2)

def area (_ : Unit) : Val :=
  let l : Surd := 10
  let t : Surd := 1
  let w : Surd := 8
  2 * (2 * (l * t) - t ^ 2) + 4 * (l * w)

end BrepBench.thicken.angle_bracket_inward
