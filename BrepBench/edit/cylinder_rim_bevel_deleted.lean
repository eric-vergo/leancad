import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.cylinder_rim_bevel_deleted

/-- A cylinder's rim chamfer deleted, so that the top and the side meet again. -/
def solid (_ : Unit) : Res Solid := do (← (drill 0 0 6 0 10).bevelled (atHeight 10) planes (.two 2 2)).edited (without cones)

def volume (_ : Unit) : Val := π * 6 ^ 2 * 10

def area (_ : Unit) : Val := 2 * π * 6 ^ 2 + 2 * π * 6 * 10

end BrepBench.edit.cylinder_rim_bevel_deleted
