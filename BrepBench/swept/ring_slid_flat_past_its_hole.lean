import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.ring_slid_flat_past_its_hole

/-- A ring slid flat by more than the width of its hole. -/
def solid (_ : Unit) : Res Solid :=
  -- (At each height the ring is a disc with a hole, which it sweeps over as it moves.)
  carried (0, -2) [.to (6, -2), .arc (6, 0) true (6, 2), .to (0, 2)] o [.to (vec 15 0 0)]

def volume (_ : Unit) : Val :=
  2 * π * 2 * 6 ^ 2 + π ^ 2 * 6 * 2 ^ 2 + 4 * π * 2 ^ 3 / 3 + 2 * 15 * (2 * 2 * 6 + π * 2 ^ 2 / 2)

def area (_ : Unit) : Val := 2 * (π * 6 ^ 2 + 2 * 6 * 15) + 2 * π * 2 * (π * 6 + 2 * 2) + 2 * π * 2 * 15

end BrepBench.swept.ring_slid_flat_past_its_hole
