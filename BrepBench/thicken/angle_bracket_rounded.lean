import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.angle_bracket_rounded

/-- A creased sheet thickened on the outside of its crease, the corner filleted. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened bracket 1 0

def volume (_ : Unit) : Val :=
  let w : Surd := 8
  let l : Surd := 10
  let t : Surd := 1
  w * (2 * (l * t) + π * t ^ 2 / 4)

def area (_ : Unit) : Val :=
  let l : Surd := 10
  let t : Surd := 1
  let w : Surd := 8
  2 * (2 * (l * t) + π * t ^ 2 / 4) + w * (4 * l + 2 * t + π * t / 2)

end BrepBench.thicken.angle_bracket_rounded
