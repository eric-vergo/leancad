import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.grooved_drum_grown

/-- A grooved drum offset outward until its groove closes. -/
def solid (_ : Unit) : Res Solid :=
  (revolve [(0, 0), (10, 0), (10, 4.2), (7, 4.2), (7, 5.8), (10, 5.8), (10, 10), (0, 10)]).grown 1

def volume (_ : Unit) : Val :=
  let Q : Val := 705 + 5 * π + 2 / 3
  let a : Surd := 4 / 5
  let M : Val := 20 * a - 10 * (a * √(1 - a ^ 2) + acos √(1 - a ^ 2)) + a ^ 3 / 3
  2 * π * (Q - M)

def area (_ : Unit) : Val :=
  let a : Surd := 4 / 5
  2 * π * (2 * 50 + 2 * (5 * π + 1) + 11 * (10 - 2 * a) + 2 * (10 * acos √(1 - a ^ 2) + a))

end BrepBench.offset.grooved_drum_grown
