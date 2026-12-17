import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.rounded_block_top_rim

/-- The top rim of a block with filleted vertical edges, filleted. -/
def solid (_ : Unit) : Res Solid :=
  do
  (← drawnRound [((-10, -6), 3), ((10, -6), 3), ((10, 6), 3), ((-10, 6), 3)] 0 5).filleted (atHeight 5) 1

def volume (_ : Unit) : Val :=
  let A := 20 * 12 - (4 - π) * 9
  let L : Surd := 40
  -- We use **Pappus's theorem** about the centroid of the section that the fillet removes from a corner.
  5 * A - (1 - π / 4) * L - 2 * π * (3 * (1 - π / 4) - (10 - 3 * π) / 12)

def area (_ : Unit) : Val :=
  let A := 20 * 12 - (4 - π) * 9
  let L : Surd := 40
  let T := 18 * 10 - (4 - π) * 4
  A + T + (L + 6 * π) * 4 + π / 2 * L + π ^ 2 * 2 + 2 * π

end BrepBench.fillet.rounded_block_top_rim
