import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.v_wheel_slid_across_block

/-- A V-edged wheel with a horizontal axis, slid straight across a block. -/
def solid (_ : Unit) : Res Solid :=
  do
    let h := 3 * tand 30
    -- We build it with its axis vertical, then lay it on its side.
    let groove ← carried (0, -h) [.to (3, -h), .to (6, 0), .to (3, h), .to (0, h)] (vec (-8) 14 0) [.to (vec 28 14 0)]
    return block (vec 0 (-5) 0) (vec 20 5 10) \ (← groove.upright)

def volume (_ : Unit) : Val := 2000 - 20 * 2 ^ 2 * tand 30

def area (_ : Unit) : Val := 1000 - 20 * 4 * tand 30 - 2 * 4 * tand 30 + 2 * 20 * 2 / cosd 30

end BrepBench.swept.v_wheel_slid_across_block
