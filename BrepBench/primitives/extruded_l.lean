import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.primitives.extruded_l

/-- An L-shaped plate. -/
def solid (_ : Unit) : Res Solid := .ok (extrude [(0, 0), (20, 0), (20, 5), (5, 5), (5, 15), (0, 15)] 0 8)

def volume (_ : Unit) : Val := 150 * 8

def area (_ : Unit) : Val := 2 * 150 + 70 * 8

end BrepBench.primitives.extruded_l
