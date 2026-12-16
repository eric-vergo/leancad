import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.octahedron_all_edges

/-- An octahedron with every edge chamfered, four chamfers meeting at each vertex. -/
def solid (_ : Unit) : Res Solid := (octahedron 10).chamferAll (root 6) true

def volume (_ : Unit) : Val := 4000 / 3 - 352 - 64

def area (_ : Unit) : Val := 8 * (√3 / 4) * (4 * √2) ^ 2 + 12 * (4 * √2 * 4) + 6 * 4 ^ 2

end BrepBench.chamfer.octahedron_all_edges
