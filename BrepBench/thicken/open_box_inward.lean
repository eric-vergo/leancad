import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.open_box_inward

/-- An open box's sheet thickened inward. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened openBox 0 1

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let t : Surd := 1
  a ^ 3 - (a - 2 * t) ^ 2 * (a - t)

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let t : Surd := 1
  6 * a ^ 2 + 4 * (a - 2 * t) * (a - t)

end BrepBench.thicken.open_box_inward
