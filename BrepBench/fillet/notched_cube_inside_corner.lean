import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.notched_cube_inside_corner

/-- A notched cube with its inside corner filleted. -/
def solid (_ : Unit) : Res Solid :=
  let inside := fun (p : P3) => ([p.x, p.y, p.z].filter (· = 10)).length ≥ 2
  (cube 20 \ block (vec 10 10 10) (vec 21 21 21)).filleted inside 3

def volume (_ : Unit) : Val :=
  let r : Surd := 3
  20 ^ 3 - 10 ^ 3 + r ^ 3 * (1 - π / 6) + 3 * (1 - π / 4) * r ^ 2 * (10 - r)

def area (_ : Unit) : Val :=
  let r : Surd := 3
  6 * 20 ^ 2 - 3 * 10 ^ 2 + 3 * (10 - r) ^ 2 + 3 * (π / 2) * r * (10 - r) + π * r ^ 2 / 2 + 3 * (1 - π / 4) * r ^ 2

end BrepBench.fillet.notched_cube_inside_corner
