import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.ball_swung_groove

/-- A sphere swept a quarter turn about an axis, half sunk into a block. -/
def solid (_ : Unit) : Res Solid :=
  do return block (vec (-6) (-6) (-8)) (vec 18 18 0) \
    (← carried (0, -3) [.arc (0, 0) true (0, 3)] (vec 12 0 0) [.round (0, 0) true (0, 12)])

def volume (_ : Unit) : Val := 24 * 24 * 8 - (π * 3 ^ 2 * (12 * π / 2) + 4 * π * 3 ^ 3 / 3) / 2

def area (_ : Unit) : Val :=
  2 * 24 * 24 + 4 * 24 * 8 - (2 * 3 * (12 * π / 2) + π * 3 ^ 2) + (π * 3 * (12 * π / 2) + 2 * π * 3 ^ 2)

end BrepBench.swept.ball_swung_groove
