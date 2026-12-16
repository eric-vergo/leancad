import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.variable_radius_edge

/-- A cube with an edge filleted from a radius of 1 at its bottom to 2 at its top. -/
def solid (_ : Unit) : Res Solid := (cube 10).eased (fun p => p.x == 10 && p.y == 10) fun p => 1 + p.z / 10

def volume (_ : Unit) : Val := 1000 - 70 / 3 * (1 - π / 4)

def area (_ : Unit) : Val := 570 - 5 * (1 - π / 4) + 15 * easedArc (1 / 10) √2 (√2 / 2)

end BrepBench.fillet.variable_radius_edge
