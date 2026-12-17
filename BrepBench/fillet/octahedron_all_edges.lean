import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.octahedron_all_edges

/-- An octahedron with every edge filleted, four fillets meeting at each vertex. -/
def solid (_ : Unit) : Res Solid := (octahedron 10).opened 2

def volume (_ : Unit) : Val :=
  let r : Surd := 2
  let s' : Surd := 10 - r * √3
  4 * s' ^ 3 / 3 + 8 * √3 * s' ^ 2 + 24 * √2 * s' * acos (1 / 3) + 32 * π / 3

def area (_ : Unit) : Val :=
  let r : Surd := 2
  let s' : Surd := 10 - r * √3
  4 * √3 * s' ^ 2 + 24 * √2 * s' * acos (1 / 3) + 16 * π

end BrepBench.fillet.octahedron_all_edges
