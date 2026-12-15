import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.open_box_outward_sharp

/-- An open box's sheet thickened outward, its edges kept sharp. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened openBox 1 0 (sharp := true)

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let t : Surd := 1
  (a + 2 * t) ^ 2 * (a + t) - a ^ 3

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let t : Surd := 1
  4 * a ^ 2 + 2 * (a + 2 * t) ^ 2 + 4 * (a + 2 * t) * (a + t)

end BrepBench.thicken.open_box_outward_sharp
