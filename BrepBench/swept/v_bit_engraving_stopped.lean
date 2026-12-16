import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.v_bit_engraving_stopped

/-- A V-shaped bit slid along in a block, starting and stopping within it. -/
def solid (_ : Unit) : Res Solid :=
  do return block (vec 0 (-10) (-10)) (vec 30 10 0) \
    (← carried (0, -2) [.to (5, 3), .to (0, 3)] (vec 5 0 0) [.to (vec 20 0 0)])

def volume (_ : Unit) : Val := 6000 - (15 * 2 ^ 2 + π / 3 * 2 ^ 3)

def area (_ : Unit) : Val := 2200 - (4 * π + 60) + 2 * 15 * (2 * √2) + π * 2 * (2 * √2)

end BrepBench.swept.v_bit_engraving_stopped
