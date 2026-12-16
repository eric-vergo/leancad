import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.drum_pushed_through_plate

/-- A drum with a horizontal axis, pushed up through a plate. -/
def solid (_ : Unit) : Res Solid :=
  do
    -- We build it with its axis vertical, then lay it on its side.
    let slot ← (← carried (0, 0) (drum 2 8) (vec 0 (-5) 6) [.to (vec 0 11 6)]).placed o (vec 0 (-1) 0) (vec 0 0 1) (vec (-1) 0 0)
    return block (vec (-20) (-5) 0) (vec 0 5 4) \ slot

def volume (_ : Unit) : Val := 800 - 8 * (2 * 2) * 4

def area (_ : Unit) : Val := 640 - 2 * 32 + (2 * 8 + 2 * 4) * 4

end BrepBench.swept.drum_pushed_through_plate
