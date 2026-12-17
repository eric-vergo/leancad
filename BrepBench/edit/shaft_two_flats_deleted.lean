import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.shaft_two_flats_deleted

/-- A shaft's two opposite flats deleted, so that the shaft is whole again. -/
def solid (_ : Unit) : Res Solid :=
  (drill 0 0 5 0 20 ∩ block (vec (-4) (-6) (-1)) (vec 4 6 21)).edited (without (lying (vec 1 0 0) 4 +++ lying (vec (-1) 0 0) 4))

def volume (_ : Unit) : Val := π * 5 ^ 2 * 20

def area (_ : Unit) : Val := 2 * π * 5 ^ 2 + 2 * π * 5 * 20

end BrepBench.edit.shaft_two_flats_deleted
