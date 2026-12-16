import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.frustum_ring_groove_deleted

/-- A cone frustum's ring groove deleted, so that the frustum is whole again. -/
def solid (_ : Unit) : Res Solid :=
  let groove := cylinders +++ lying zAxis 8 +++ lying (-zAxis) (-12) +++ lying zAxis 12 +++ lying (-zAxis) (-8)
  (frustum o (vec 0 0 20) 6 3 \ (drill 0 0 7 8 12 \ drill 0 0 4 8 12)).edited (without groove)

def volume (_ : Unit) : Val := π * 20 / 3 * (6 ^ 2 + 6 * 3 + 3 ^ 2)

def area (_ : Unit) : Val := π * (6 ^ 2 + 3 ^ 2) + π * (6 + 3) * √(20 ^ 2 + 3 ^ 2)

end BrepBench.edit.frustum_ring_groove_deleted
