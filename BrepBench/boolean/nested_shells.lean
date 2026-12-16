import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.nested_shells

/-- Three bodies, each nested in another's cavity. -/
def solid (_ : Unit) : Res Solid := .ok <|
  (ball o 10 \ ball (vec 1 0 0) 8) ∪ (ball (vec 1 1 0) 6 \ ball (vec 1 1 1) 4) ∪
    ball (vec 1 (ratio 3 2) (ratio 3 2)) 2

def volume (_ : Unit) : Val := 4 * π * (10 ^ 3 - 8 ^ 3 + 6 ^ 3 - 4 ^ 3 + 2 ^ 3) / 3

def area (_ : Unit) : Val := 4 * π * (10 ^ 2 + 8 ^ 2 + 6 ^ 2 + 4 ^ 2 + 2 ^ 2)

end BrepBench.boolean.nested_shells
