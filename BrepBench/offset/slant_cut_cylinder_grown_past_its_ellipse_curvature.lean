import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.slant_cut_cylinder_grown_past_its_ellipse_curvature

/-- A cylinder cut off at 45°, offset outward by more than the radius of curvature of its oblique rim at the ends. -/
def solid (_ : Unit) : Res Solid := (slantCut (√2 / 2) (√2 / 2)).grown (5 / 2)

def volume (_ : Unit) : Val := steiner (90 * π) (slantArea (√2 / 2)) (slantBend (√2 / 2)) (5 / 2)

def area (_ : Unit) : Val := steinerArea (slantArea (√2 / 2)) (slantBend (√2 / 2)) (5 / 2)

end BrepBench.offset.slant_cut_cylinder_grown_past_its_ellipse_curvature
