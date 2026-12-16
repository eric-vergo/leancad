import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.slant_cut_cylinder_grown

/-- A cylinder cut off at 45°, offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (slantCut (√2 / 2) (√2 / 2)).grown (1)

def volume (_ : Unit) : Val := steiner (90 * π) (slantArea (√2 / 2)) (slantBend (√2 / 2)) (1)

def area (_ : Unit) : Val := steinerArea (slantArea (√2 / 2)) (slantBend (√2 / 2)) (1)

end BrepBench.offset.slant_cut_cylinder_grown
