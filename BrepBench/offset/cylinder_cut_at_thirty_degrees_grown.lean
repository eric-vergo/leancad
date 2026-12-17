import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.cylinder_cut_at_thirty_degrees_grown

/-- A cylinder cut off at 30°, offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (slantCut (√3 / 2) (1 / 2)).grown (1)

def volume (_ : Unit) : Val := steiner (90 * π) (slantArea (√3 / 2)) (slantBend (√3 / 2)) (1)

def area (_ : Unit) : Val := steinerArea (slantArea (√3 / 2)) (slantBend (√3 / 2)) (1)

end BrepBench.offset.cylinder_cut_at_thirty_degrees_grown
