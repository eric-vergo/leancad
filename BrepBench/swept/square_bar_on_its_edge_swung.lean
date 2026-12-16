import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.square_bar_on_its_edge_swung

/-- A square bar standing on one edge, swept a quarter turn about an axis beside it. -/
def solid (_ : Unit) : Res Solid :=
  do
    -- The bar where it starts and where it stops, and between them everything its widest horizontal section passes through.
    let bar := extrude [(4, 0), (6, -2), (8, 0), (6, 2)] 0 3
    return unions [bar, (revolve [(4, 0), (8, 0), (8, 3), (4, 3)]).sector 0 1, ← bar.turned 0 1]

def volume (_ : Unit) : Val := 3 * (8 + π / 2 * (8 ^ 2 - 4 ^ 2) / 2)

def area (_ : Unit) : Val := 2 * (8 + 12 * π) + 3 * (π / 2 * (8 + 4) + 4 * (2 * √2))

end BrepBench.swept.square_bar_on_its_edge_swung
