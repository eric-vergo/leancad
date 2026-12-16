import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.slant_cut_cylinder_grown_by_one_and_a_half

/-- A cylinder cut off at 45°, offset outward by 1.5. -/
def solid (_ : Unit) : Res Solid := (slantCut (√2 / 2) (√2 / 2)).grown (3 / 2)

def volume (_ : Unit) : Val := steiner (90 * π) (slantArea (√2 / 2)) (slantBend (√2 / 2)) (3 / 2)

def area (_ : Unit) : Val := steinerArea (slantArea (√2 / 2)) (slantBend (√2 / 2)) (3 / 2)

end BrepBench.offset.slant_cut_cylinder_grown_by_one_and_a_half
