import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.variable_distance_edge

/-- A cube with an edge cut back by 1 at its foot and 3 at its top on the one face, and by 2 on the other. -/
def solid (_ : Unit) : Res Solid :=
  (cube 10).bevelledTo (fun p => p.x == 10 && p.y == 10) (fun | .plane n _ => !n.x.isZero | _ => false) fun p => .two (1 + p.z / 5) 2

def volume (_ : Unit) : Val := 980

def area (_ : Unit) : Val :=
  -- The cut at `d = 1 + z / 5` and `t` of the way over: `√(d² + 2² + (2 t / 5)²) dt dz`.
  556 + 25 / 2 * (domed 3 (2 / 5) 2 - domed 1 (2 / 5) 2)

end BrepBench.chamfer.variable_distance_edge
