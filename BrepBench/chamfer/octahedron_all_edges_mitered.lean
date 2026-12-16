import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.octahedron_all_edges_mitered

/-- An octahedron with every edge chamfered, its vertices mitered. -/
def solid (_ : Unit) : Res Solid := (octahedron 10).chamferAll (root 6) false

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let R : Surd := 52 / 3
  let k : Surd := 2
  4 / 3 * a ^ 3 - 8 * (3 * R - k ^ 3)

def area (_ : Unit) : Val := 8 * (√3 / 4) * (4 * √2) ^ 2 + 12 * (4 * √2 * 4 + 2 * (4 * 2 * √2) / 2)

end BrepBench.chamfer.octahedron_all_edges_mitered
