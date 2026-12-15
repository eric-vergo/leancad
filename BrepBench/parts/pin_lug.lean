import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.parts.pin_lug

/-- A pin lug. -/
def solid (_ : Unit) : Res Solid :=
  .ok (block (vec 0 (-5) 0) (vec 80 5 40) \ Solid.cylinder (vec 60 (-6) 20) (vec 60 6 20) 8)

def volume (_ : Unit) : Val := 80 * 40 * 10 - π * 8 ^ 2 * 10

def area (_ : Unit) : Val := 2 * (80 * 40 - π * 8 ^ 2) + 2 * (80 + 40) * 10 + 2 * π * 8 * 10

end BrepBench.parts.pin_lug
