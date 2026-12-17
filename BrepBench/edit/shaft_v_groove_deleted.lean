import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.shaft_v_groove_deleted

/-- A shaft's V-groove deleted, so that the shaft is whole again. -/
def solid (_ : Unit) : Res Solid :=
  (revolve [(0, 0), (5, 0), (5, 8), (3, 10), (5, 12), (5, 20), (0, 20)]).edited (without cones)

def volume (_ : Unit) : Val := π * 5 ^ 2 * 20

def area (_ : Unit) : Val := 2 * π * 5 ^ 2 + 2 * π * 5 * 20

end BrepBench.edit.shaft_v_groove_deleted
