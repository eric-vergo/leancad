import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.rounded_l_plate_top_rim

/-- A rounded L-shaped plate with the rim of its top chamfered all the way round. -/
def solid (_ : Unit) : Res Solid := do
  let plate ← drawnRound [((0, 0), 5), ((60, 0), 5), ((60, 20), 5), ((20, 20), 5), ((20, 40), 5), ((0, 40), 5)] 0 12
  plate.bevelled (atHeight 12) (facing zAxis 12) (.two 2 2)

def volume (_ : Unit) : Val := let a : Val := 1500 + 25 * π; let l : Val := 140 + 15 * π; 12 * a - 2 * l + 8 * π / 3

def area (_ : Unit) : Val := let a : Val := 1500 + 25 * π; let l : Val := 140 + 15 * π; 2 * a - 2 * l + 4 * π + 10 * l + √2 * (2 * l - 4 * π)

end BrepBench.chamfer.rounded_l_plate_top_rim
