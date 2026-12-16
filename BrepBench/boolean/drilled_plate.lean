import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.drilled_plate

/-- A plate with nine drilled holes. -/
def solid (_ : Unit) : Res Solid := .ok <|
  cuts (block o (vec 100 20 10)) ((List.range 9).map fun k => drill (Surd.ofRat (10 * (k + 1 : Nat))) 10 2 (-1) 11)

def volume (_ : Unit) : Val := 100 * 20 * 10 - 9 * π * 2 ^ 2 * 10

def area (_ : Unit) : Val := 6400 - 9 * 2 * π * 2 ^ 2 + 9 * 2 * π * 2 * 10

end BrepBench.boolean.drilled_plate
