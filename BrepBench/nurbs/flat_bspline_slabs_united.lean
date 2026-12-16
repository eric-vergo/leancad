import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.nurbs.flat_bspline_slabs_united

/-- Two slabs, one on the other, overlapping over 5 by 7. The bench models the faces where they touch as flat
splines, but the solid is the same. -/
def solid (_ : Unit) : Res Solid := .ok (block o (vec 10 10 4) ∪ block (vec 5 3 4) (vec 15 13 7))

def volume (_ : Unit) : Val := 10 * 10 * 4 + 10 * 10 * 3

def area (_ : Unit) : Val := 360 + 320 - 2 * (5 * 7)

end BrepBench.nurbs.flat_bspline_slabs_united
