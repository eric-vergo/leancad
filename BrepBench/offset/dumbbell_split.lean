import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.dumbbell_split

/-- A dumbbell offset inward until it splits into two bodies. -/
def solid (_ : Unit) : Res Solid := dumbbell.shrunk 1.5

def volume (_ : Unit) : Val :=
  let β : Val := 3 - √5 / 2 - 9 / 4 * acos √(1 - (2 / 3) ^ 2)
  2 * 3 * (49 + β)

def area (_ : Unit) : Val :=
  let β : Val := 3 - √5 / 2 - 9 / 4 * acos √(1 - (2 / 3) ^ 2)
  4 * (49 + β) + 6 * (26 + 3 * acos √(1 - (2 / 3) ^ 2))

end BrepBench.offset.dumbbell_split
