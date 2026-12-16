import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.cube_turned_a_hair

/-- The union of a cube and a copy of itself rotated a hair. -/
def solid (_ : Unit) : Res Solid := do
  let c := block (vec (-5) (-5) 0) (vec 5 5 10)
  let (x, y) := degrees 0.001
  return c ∪ (← c.turned x y)

def volume (_ : Unit) : Val :=
  let s : Surd := 10
  let c : Surd := s / (1 + sind (1/1000) + cosd (1/1000))
  let U : Surd := s ^ 2 + 2 * c ^ 2 * sind (1/1000) * cosd (1/1000)
  10 * U

def area (_ : Unit) : Val :=
  let s : Surd := 10
  let c : Surd := s / (1 + sind (1/1000) + cosd (1/1000))
  let U : Surd := s ^ 2 + 2 * c ^ 2 * sind (1/1000) * cosd (1/1000)
  let P : Surd := 8 * c * (cosd (1/1000) + sind (1/1000))
  2 * U + s * P

end BrepBench.tangent.cube_turned_a_hair
