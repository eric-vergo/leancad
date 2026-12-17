import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.feature.hole_through_the_upper_arm

/-- A hole drilled through the upper arm only. -/
def solid (_ : Unit) : Res Solid := do
  let bracket := (extrude [(0, 0), (40, 0), (40, 6), (6, 6), (6, 24), (40, 24), (40, 30), (0, 30)] (-10) 10).upright
  -- The gap's floor is the first wall's far side, so the drill stops in the gap.
  return (← bracket) \ drill 28 0 4 24 31

def volume (_ : Unit) : Val := 588 * 20 - π * 4 ^ 2 * 6

def area (_ : Unit) : Val := 2 * 588 + 208 * 20 - 2 * π * 4 ^ 2 + 2 * π * 4 * 6

end BrepBench.feature.hole_through_the_upper_arm
