import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.cylinder_rim_to_point

/-- A cylinder whose rim is chamfered to a point. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 5 0 10).bevelled (atHeight 10) planes (.two 5 5)

def volume (_ : Unit) : Val := π * 5 ^ 2 * 5 + π * 5 ^ 2 * 5 / 3

def area (_ : Unit) : Val := π * 5 ^ 2 + 2 * π * 5 * 5 + π * 5 * 5 * √2

end BrepBench.chamfer.cylinder_rim_to_point
