import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.boxes_cut

/-- One block cut by another. -/
def solid (_ : Unit) : Res Solid := .ok (blockA \ blockB)

def volume (_ : Unit) : Val := 1000 - 250

def area (_ : Unit) : Val := 2 * 75 + 40 * 10

end BrepBench.boolean.boxes_cut
