import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.boss_deleted

/-- A plate's boss deleted, so that the plate's top closes over where the boss stood. -/
def solid (_ : Unit) : Res Solid :=
  (drill 0 0 8 (-4) 0 ∪ drill 0 0 3 0 8).edited (without (lying zAxis 8 +++ fun s => match s with | .cyl _ _ r2 => r2 = 9 | _ => false))

def volume (_ : Unit) : Val := π * 8 ^ 2 * 4

def area (_ : Unit) : Val := 2 * π * 8 ^ 2 + 2 * π * 8 * 4

end BrepBench.edit.boss_deleted
