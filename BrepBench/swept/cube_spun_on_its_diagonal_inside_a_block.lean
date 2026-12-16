import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.cube_spun_on_its_diagonal_inside_a_block

/-- A cube revolved about its long diagonal, cut out of a block. -/
def solid (_ : Unit) : Res Solid :=
  do
    -- Two cones from the ends of the diagonal, and between them the surface traced by the six edges that don't touch it.
    let k := 1 / root 3
    let cone := revolve [(0, -3 * k), (2 * √(2 / 3 : Surd), -k), (0, -k)]
    let other := revolve [(0, 3 * k), (0, k), (2 * √(2 / 3 : Surd), k)]
    let (a, b) := (1 / root 2, 1 / root 6)
    return block (vec (-3) (-3) (-3)) (vec 3 3 3) \ (← (unions [cone, quadric 2 0 2 (-k) k, other]).placed o (vec a (-a) 0) (vec b b (-2 * b)) (vec k k k))

def volume (_ : Unit) : Val := 6 ^ 3 - 8 * π / √3

def area (_ : Unit) : Val := 6 * 6 ^ 2 + 2 * (π * √(8 / 3 : Surd) * 2) + 2 * π * √(2 / 3 : Surd) * (√2 + arsinh 1)

end BrepBench.swept.cube_spun_on_its_diagonal_inside_a_block
