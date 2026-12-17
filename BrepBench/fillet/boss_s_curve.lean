import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.boss_s_curve

/-- A boss whose root and rim fillets meet. -/
def solid (_ : Unit) : Res Solid :=
  (block (vec (-20) (-20) 0) (vec 20 20 4) ∪ drill 0 0 5 4 8).filleted (fun p => p.x * p.x + p.y * p.y = 25) 2

def volume (_ : Unit) : Val := 6400 + 100 * π + 8 * π / 3 * (10 - 3 * π)

def area (_ : Unit) : Val := 3840 - 40 * π + 20 * π ^ 2

end BrepBench.fillet.boss_s_curve
