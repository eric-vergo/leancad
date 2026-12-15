import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.parts.v_belt_pulley

/-- A V-belt pulley. -/
def solid (_ : Unit) : Res Solid :=
  .ok (cuts (drill 0 0 12 (-14) 14 ∪ drill 0 0 28 (-9) 9) [drill 0 0 6 (-15) 15, revolve [(22, 0), (29, -5), (29, 5)]])

def volume (_ : Unit) : Val := 14544 * π - 9360 * π / 7

def area (_ : Unit) : Val := 2 * π * (12 ^ 2 - 6 ^ 2) + 2 * 2 * π * 12 * 5 + 2 * π * (28 ^ 2 - 12 ^ 2) + 2 * π * 6 * 28 + 2 * π * 28 * (18 - 60 / 7) + 2 * π * (22 + 28) * √(6 ^ 2 + (30 / 7) ^ 2)

end BrepBench.parts.v_belt_pulley
