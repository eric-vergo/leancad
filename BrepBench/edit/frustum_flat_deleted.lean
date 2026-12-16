import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.frustum_flat_deleted

/-- A cone frustum's flat face deleted, so that the frustum is whole again. -/
def solid (_ : Unit) : Res Solid :=
  (frustum o (vec 0 0 20) 6 3 ∩ halfSpace (vec 0 (-1) 0) 4).edited (without (lying (vec 0 (-1) 0) 4))

def volume (_ : Unit) : Val := π * 20 / 3 * (6 ^ 2 + 6 * 3 + 3 ^ 2)

def area (_ : Unit) : Val := π * (6 ^ 2 + 3 ^ 2) + π * (6 + 3) * √(20 ^ 2 + 3 ^ 2)

end BrepBench.edit.frustum_flat_deleted
