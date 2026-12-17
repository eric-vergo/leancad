import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.angle_bracket_sharp

/-- A creased sheet thickened on the outside of its crease, the corner kept sharp. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened bracket 1 0 (sharp := true)

def volume (_ : Unit) : Val :=
  let w : Surd := 8
  let l : Surd := 10
  let t : Surd := 1
  w * ((l + t) * t + l * t)

def area (_ : Unit) : Val :=
  let l : Surd := 10
  let t : Surd := 1
  let w : Surd := 8
  2 * ((l + t) * t + l * t) + w * (4 * l + 4 * t)

end BrepBench.thicken.angle_bracket_sharp
