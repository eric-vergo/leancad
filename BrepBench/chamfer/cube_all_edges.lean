import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.cube_all_edges

/-- A cube with every edge chamfered. -/
def solid (_ : Unit) : Res Solid := (cube 10).chamferAll 2 true

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let d : Surd := 2
  a ^ 3 - 12 * (d ^ 2 / 2) * (a - 2 * d) - 8 * (d ^ 3 - d ^ 3 / 6)

def area (_ : Unit) : Val :=
  let a : Surd := 10
  let d : Surd := 2
  6 * (a - 2 * d) ^ 2 + 12 * (a - 2 * d) * d * √2 + 8 * (√3 / 4) * (d * √2) ^ 2

end BrepBench.chamfer.cube_all_edges
