import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.open_box_outward_rounded

/-- An open box's sheet thickened outward, its edges filleted. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened openBox 1 0

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let t : Surd := 1
  5 * a ^ 2 * t + 8 * π * t ^ 2 * a / 4 + 4 * π * t ^ 3 / 6

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let t : Surd := 1
  10 * a ^ 2 + 8 * π * (t * a) / 2 + 4 * π * t ^ 2 / 2 + 4 * (a * t) + π * t ^ 2

end BrepBench.thicken.open_box_outward_rounded
