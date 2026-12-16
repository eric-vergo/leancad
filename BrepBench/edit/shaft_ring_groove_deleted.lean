import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.shaft_ring_groove_deleted

/-- A shaft's ring groove deleted, so that the shaft is whole again. -/
def solid (_ : Unit) : Res Solid :=
  let groove := lying zAxis 12 +++ lying (-zAxis) (-8) +++ fun s => match s with | .cyl _ _ r2 => r2 = 16 | _ => false
  (drill 0 0 5 0 20 \ (drill 0 0 6 8 12 \ drill 0 0 4 8 12)).edited (without groove)

def volume (_ : Unit) : Val := π * 5 ^ 2 * 20

def area (_ : Unit) : Val := 2 * π * 5 ^ 2 + 2 * π * 5 * 20

end BrepBench.edit.shaft_ring_groove_deleted
