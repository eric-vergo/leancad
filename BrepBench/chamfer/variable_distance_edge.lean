import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.variable_distance_edge

/-- A cube with a variable chamfer on one edge: 1 at the bottom and 3 at the top on one face, and 2 on the other. -/
def solid (_ : Unit) : Res Solid :=
  (cube 10).bevelledTo (fun p => p.x == 10 && p.y == 10) (fun | .plane n _ => !n.x.isZero | _ => false) fun p => .two (1 + p.z / 5) 2

def volume (_ : Unit) : Val := 980

def area (_ : Unit) : Val :=
  -- The chamfer face at `d = 1 + z / 5`, a fraction `t` of the way across: `√(d² + 2² + (2 t / 5)²) dt dz`.
  556 + 25 / 2 * (domed 3 (2 / 5) 2 - domed 1 (2 / 5) 2)

end BrepBench.chamfer.variable_distance_edge
