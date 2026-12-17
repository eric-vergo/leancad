import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.tube_bore_ring_groove_deleted

/-- A tube's internal ring groove deleted, so that the bore is whole again. -/
def solid (_ : Unit) : Res Solid :=
  let groove := lying zAxis 12 +++ lying (-zAxis) (-8) +++ fun s => match s with | .cyl _ _ r2 => r2 = 36 | _ => false
  (cuts (drill 0 0 10 0 20) [drill 0 0 4 (-1) 21, drill 0 0 6 8 12]).edited (without groove)

def volume (_ : Unit) : Val := π * (10 ^ 2 - 4 ^ 2) * 20

def area (_ : Unit) : Val := 2 * π * (10 ^ 2 - 4 ^ 2) + 2 * π * 10 * 20 + 2 * π * 4 * 20

end BrepBench.edit.tube_bore_ring_groove_deleted
