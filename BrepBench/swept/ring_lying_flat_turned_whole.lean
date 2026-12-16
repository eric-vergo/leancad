import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.ring_lying_flat_turned_whole

/-- A ring lying flat, swept a full turn about an axis outside it. -/
def solid (_ : Unit) : Res Solid :=
  -- (At each height the ring is a disc with a hole, which it sweeps over as it moves.)
  carried (0, -1) [.to (3, -1), .arc (3, 0) true (3, 1), .to (0, 1)] (vec 8 0 0) [.round (0, 0) true (8, 0)]

def volume (_ : Unit) : Val := 2 * π * 8 * (4 * 1 * 3 + π * 1 ^ 2)

def area (_ : Unit) : Val := 4 * π * 8 * (π * 1 + 2 * 3)

end BrepBench.swept.ring_lying_flat_turned_whole
