import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.variable_radius_to_a_point

/-- A cube with an edge rounded from a radius of 2 at its foot to nothing at its top. -/
def solid (_ : Unit) : Res Solid := (cube 10).eased (fun p => p.x == 10 && p.y == 10) fun p => 2 - p.z / 5

def volume (_ : Unit) : Val := 1000 - 40 / 3 * (1 - π / 4)

def area (_ : Unit) : Val := 580 - 4 * (1 - π / 4) + 10 * easedArc (1 / 5) √2 (√2 / 2)

end BrepBench.fillet.variable_radius_to_a_point
