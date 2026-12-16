import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.square_bar_on_its_edge_swung

/-- A square bar, standing on an edge of its side, swung a quarter turn about an axis beside it. -/
def solid (_ : Unit) : Res Solid :=
  (extrude [(4, 0), (6, -2), (8, 0), (6, 2)] 0 3).turn o (vec 0 0 1) (1, 0) (0, 1)

def volume (_ : Unit) : Val := 3 * (8 + π / 2 * (8 ^ 2 - 4 ^ 2) / 2)

def area (_ : Unit) : Val := 2 * (8 + 12 * π) + 3 * (π / 2 * (8 + 4) + 4 * (2 * √2))

end BrepBench.swept.square_bar_on_its_edge_swung
