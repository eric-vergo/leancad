import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.slant_cut_cylinder_grown_by_four

/-- A cylinder cut off at 45°, offset outward by 4. -/
def solid (_ : Unit) : Res Solid := (slantCut (√2 / 2) (√2 / 2)).grown (4)

def volume (_ : Unit) : Val := steiner (90 * π) (slantArea (√2 / 2)) (slantBend (√2 / 2)) (4)

def area (_ : Unit) : Val := steinerArea (slantArea (√2 / 2)) (slantBend (√2 / 2)) (4)

end BrepBench.offset.slant_cut_cylinder_grown_by_four
