import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.small_cube_raised_a_hundredth_common

/-- The intersection of a small cube and a copy raised a hundredth of its side. -/
def solid (_ : Unit) : Res Solid := .ok (smallCube 0 ∩ smallCube 0.000015)

def volume (_ : Unit) : Val :=
  let s : Surd := 3 / 2000
  let t : Surd := 3 / 200000
  s ^ 2 * (s - t)

def area (_ : Unit) : Val :=
  let s : Surd := 3 / 2000
  let t : Surd := 3 / 200000
  2 * s ^ 2 + 4 * s * (s - t)

end BrepBench.tangent.small_cube_raised_a_hundredth_common
