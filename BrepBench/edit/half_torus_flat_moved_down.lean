import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.half_torus_flat_moved_down

/-- The upper half of a torus with its flat face moved 2 out of it, the torus running on to meet it. -/
def solid (_ : Unit) : Res Solid :=
  (ring o zAxis 10 4 ∩ halfSpace (-zAxis) 0).edited (moving (-zAxis) 0 2)

def volume (_ : Unit) : Val := 20 * π * (32 * π / 3 + 4 * √3)

def area (_ : Unit) : Val := 320 * π * π / 3 + 80 * π * √3

end BrepBench.edit.half_torus_flat_moved_down
