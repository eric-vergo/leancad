import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.parts.shelf_bracket

/-- A shelf bracket with a filleted inside corner. -/
def solid (_ : Unit) : Res Solid :=
  -- The outline is drawn in the xz plane, and the plate extends 5 to either side of y = 0.
  (extrudePath (0, 0) [.to (20, 0), .to (20, 92), .arc (28, 92) false (28, 100), .to (100, 100), .to (100, 120),
    .to (0, 120)] (-5) 5).upright

def volume (_ : Unit) : Val := 10 * (120 * 20 + 80 * 20 + 8 ^ 2 * (1 - π / 4))

def area (_ : Unit) : Val := 2 * (4064 - 16 * π) + 10 * (20 + 92 + 4 * π + 72 + 20 + 100 + 120)

end BrepBench.parts.shelf_bracket
