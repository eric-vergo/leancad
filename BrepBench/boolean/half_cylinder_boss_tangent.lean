import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.half_cylinder_boss_tangent

/-- A cube with a half-round end. -/
def solid (_ : Unit) : Res Solid := .ok (blockA ∪ drill 10 5 5 0 10)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 10
  1000 + π * r ^ 2 * h / 2

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let h : Surd := 10
  2 * (100 + π * r ^ 2 / 2) + 300 + π * (r * h)

end BrepBench.boolean.half_cylinder_boss_tangent
