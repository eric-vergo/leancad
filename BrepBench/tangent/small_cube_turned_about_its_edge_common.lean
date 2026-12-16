import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.small_cube_turned_about_its_edge_common

/-- The intersection of a small cube and a copy rotated 1.2° about one of its edges. -/
def solid (_ : Unit) : Res Solid := do
  let (c, s) := degrees 1.2
  return cube 0.001 ∩ (← (cube 0.001).turned c s)

def volume (_ : Unit) : Val :=
  let s : Surd := 1 / 1000
  s ^ 3 * (1 - sind (6/5)) / cosd (6/5)

def area (_ : Unit) : Val :=
  let s : Surd := 1 / 1000
  2 * s ^ 2 + 4 * s ^ 2 * (1 - sind (6/5)) / cosd (6/5)

end BrepBench.tangent.small_cube_turned_about_its_edge_common
