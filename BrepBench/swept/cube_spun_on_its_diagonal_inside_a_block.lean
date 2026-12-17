import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.swept.cube_spun_on_its_diagonal_inside_a_block

/-- A cube revolved about its long diagonal, cut out of a block. -/
def solid (_ : Unit) : Res Solid :=
  do return block (vec (-3) (-3) (-3)) (vec 3 3 3) \ (← (block (vec (-1) (-1) (-1)) (vec 1 1 1)).spin o (vec 1 1 1))

def volume (_ : Unit) : Val := 6 ^ 3 - 8 * π / √3

def area (_ : Unit) : Val := 6 * 6 ^ 2 + 2 * (π * √(8 / 3 : Surd) * 2) + 2 * π * √(2 / 3 : Surd) * (√2 + arsinh 1)

end BrepBench.swept.cube_spun_on_its_diagonal_inside_a_block
