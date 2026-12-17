import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.dumbbell_neck_filled

/-- A dumbbell plate shelled thicker than its neck, so that the inner walls cross and the neck fills in. -/
def solid (_ : Unit) : Res Solid := dumbbell.hollowed 1.5 top

def volume (_ : Unit) : Val :=
  let β : Val := 3 - √5 / 2 - 9 / 4 * acos √(1 - (2 / 3) ^ 2)
  6 * 208 - 9 / 2 * 2 * (49 + β)

def area (_ : Unit) : Val := 920 + 9 / 2 * 2 * (26 + 3 * acos √(1 - (2 / 3) ^ 2))

end BrepBench.shell.dumbbell_neck_filled
