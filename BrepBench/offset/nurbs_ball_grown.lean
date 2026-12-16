import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.nurbs_ball_grown

/-- A ball made of a single spline surface, offset outward. -/
def solid (_ : Unit) : Res Solid := do (← (splineBall o).side o).grown 2

def volume (_ : Unit) : Val := 4 * π * 7 ^ 3 / 3

def area (_ : Unit) : Val := 4 * π * 7 ^ 2

end BrepBench.offset.nurbs_ball_grown
