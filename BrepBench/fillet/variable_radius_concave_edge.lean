import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.variable_radius_concave_edge

/-- An L with its inside edge filleted, from a radius of 1 to 3. -/
def solid (_ : Unit) : Res Solid :=
  (block o (vec 20 10 4) ∪ block o (vec 6 10 12)).eased (fun p => p.x == 6 && p.z == 4) fun p => 1 + p.y / 5

def volume (_ : Unit) : Val := 1280 + 130 / 3 * (1 - π / 4)

def area (_ : Unit) : Val := 856 + 10 * (1 - π / 4) + 20 * easedArc (1 / 5) √2 (√2 / 2)

end BrepBench.fillet.variable_radius_concave_edge
