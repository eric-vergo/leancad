import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.knife_edge

/-- A knife edge of 5° rounded. -/
def solid (_ : Unit) : Res Solid :=
  (extrude [(0, 0), (10, 0), (10, 10 * tanDeg 5)] 0 6).filleted (fun p => p.x = 0 && p.y = 0) 0.1

def volume (_ : Unit) : Val :=
  let r : Surd := 1 / 10
  6 * (50 * tand 5 - r ^ 2 * (sind 5 / (1 - cosd 5) - (π - acos (cosd 5)) / 2))

def area (_ : Unit) : Val :=
  let r : Surd := 1 / 10
  let P : Val := 50 * tand 5 - r ^ 2 * (sind 5 / (1 - cosd 5) - (π - acos (cosd 5)) / 2)
  2 * P + 6 * (10 + 10 * tand 5 + 10 / cosd 5 - 2 * r * (sind 5 / (1 - cosd 5)) + r * (π - acos (cosd 5)))

end BrepBench.fillet.knife_edge
