import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.boxes_union

/-- The union of two overlapping blocks. -/
def solid (_ : Unit) : Res Solid := .ok (blockA ∪ blockB)

def volume (_ : Unit) : Val := 2 * 1000 - 5 * 5 * 10

def area (_ : Unit) : Val := 2 * 175 + 60 * 10

end BrepBench.boolean.boxes_union
