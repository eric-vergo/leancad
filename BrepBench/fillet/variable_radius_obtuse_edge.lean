import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.variable_radius_obtuse_edge

/-- A hexagonal prism with one edge filleted, from a radius of 1 to 4. -/
def solid (_ : Unit) : Res Solid :=
  let h := 3 * √3
  (extrude [(6, 0), (3, h), (-3, h), (-6, 0), (-3, -h), (3, -h)] 0 10).eased (fun p => p.x == 6) fun p => 1 + 3 * p.z / 10

def volume (_ : Unit) : Val := 540 * √3 - 70 * (1 / √3 - π / 6)

def area (_ : Unit) : Val := 108 * √3 + 360 - 50 / √3 - 17 * (1 / √3 - π / 6) + 25 * easedArc (3 / 10) (2 / √3) (√3 / 2)

end BrepBench.fillet.variable_radius_obtuse_edge
