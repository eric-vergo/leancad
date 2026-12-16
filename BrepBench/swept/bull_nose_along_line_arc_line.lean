import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.bull_nose_along_line_arc_line

/-- A bull-nose end mill swept along a line, an arc and a line. -/
def solid (_ : Unit) : Res Solid :=
  do return block (vec (-10) (-10) (-10)) (vec 40 40 0) \
    (← carried (0, 0) [.to (1.5, 0), .arc (1.5, 0.5) true (2, 0.5), .to (2, 6.5), .to (0, 6.5)] (vec 0 0 (-1.5))
      [.to (vec 20 0 (-1.5)), .round (20, 10) true (30, 10), .to (vec 30 30 (-1.5))])

def volume (_ : Unit) : Val :=
  let L := 40 + 5 * π
  -- The groove's cross-section, and the part of the mill below the top.
  let A := 2 * (1.5 * 0.5 + π / 16) + 4
  let V := π * (1.5 ^ 2 * 0.5 + 2 * 1.5 * π / 16 + (0.125 - 0.125 / 3)) + 4 * π
  50 * 50 * 10 - (A * L + V)

def area (_ : Unit) : Val :=
  let L := 40 + 5 * π
  7000 - (4 * L + 4 * π) + (3 * L + 2.25 * π) + 2 * L * (0.5 * π / 2 + 1) + 2 * π * 0.5 * (1.5 * π / 2 + 0.5) + 2 * π * 2 * 1

end BrepBench.swept.bull_nose_along_line_arc_line
