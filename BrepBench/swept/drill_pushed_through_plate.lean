import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.drill_pushed_through_plate

/-- A drill pushed straight down through a plate. -/
def solid (_ : Unit) : Res Solid :=
  -- The drill's point takes the cotangent of 59°, rounded as `degrees` rounds it.
  do return block (vec 0 (-5) 0) (vec 20 5 4) \
    (← carried (0, 6) [.to (2, 6 + 2 * cotd 59), .to (2, 14), .to (0, 14)] (vec 10 0 0) [.to (vec 10 0 (-20))]).withMark
      (degreesExactness 59)

def volume (_ : Unit) : Val := 20 * 10 * 4 - π * 2 ^ 2 * 4

def area (_ : Unit) : Val := 640 - 2 * (π * 2 ^ 2) + 2 * π * 2 * 4

end BrepBench.swept.drill_pushed_through_plate
