import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.flanged_drum_shrunk

/-- A flanged drum offset inward until its flange disappears. -/
def solid (_ : Unit) : Res Solid :=
  (revolve [(0, 0), (8, 0), (8, 2.2), (11, 2.2), (11, 3.8), (8, 3.8), (8, 6), (0, 6)]).shrunk 1

def volume (_ : Unit) : Val :=
  let a : Surd := 4 / 5
  π * 7 ^ 2 * 4 + 2 * π * (16 * a - 8 * (a * √(1 - a ^ 2) + acos √(1 - a ^ 2)) - a ^ 3 / 3)

def area (_ : Unit) : Val :=
  let a : Surd := 4 / 5
  2 * π * (49 + 7 * (4 - 2 * a) + 2 * (8 * acos √(1 - a ^ 2) - a))

end BrepBench.offset.flanged_drum_shrunk
