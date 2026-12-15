import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.cylinder_inscribed_through_a_cube

/-- A cylinder inscribed through a cube. -/
def solid (_ : Unit) : Res Solid :=
  .ok (block (vec (-5) (-5) (-5)) (vec 5 5 5) ∪ Solid.cylinder (vec (-10) 0 0) (vec 10 0 0) 5)

def volume (_ : Unit) : Val := 1000 + 250 * π

def area (_ : Unit) : Val := 600 + 100 * π

end BrepBench.tangent.cylinder_inscribed_through_a_cube
