import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.shaft_open_keyway_deleted

/-- A shaft's open keyway deleted, so that the shaft is whole again. -/
def solid (_ : Unit) : Res Solid :=
  let key := lying (vec 0 1 0) (-3) +++ lying (vec 1 0 0) 1 +++ lying (vec (-1) 0 0) 1 +++ lying (-zAxis) (-8)
  (drill 0 0 5 0 20 \ block (vec (-1) (-6) 8) (vec 1 (-3) 21)).edited (without key)

def volume (_ : Unit) : Val := π * 5 ^ 2 * 20

def area (_ : Unit) : Val := 2 * π * 5 ^ 2 + 2 * π * 5 * 20

end BrepBench.edit.shaft_open_keyway_deleted
