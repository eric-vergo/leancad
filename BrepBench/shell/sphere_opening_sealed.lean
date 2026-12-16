import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.sphere_opening_sealed

/-- A sphere cut by a plane and shelled open at the cut, the cavity never reaching it. -/
def solid (_ : Unit) : Res Solid := (ball o 5 ∩ halfSpace zAxis 4.5).shell 1 (facing zAxis 4.5)

def volume (_ : Unit) : Val :=
  let h : Surd := 9 / 2
  π * (25 * (h + 5) - (h ^ 3 + 125) / 3) - 4 * π * 4 ^ 3 / 3

def area (_ : Unit) : Val :=
  let h : Surd := 9 / 2
  2 * π * 5 * (h + 5) + π * (25 - h ^ 2) + 4 * π * 4 ^ 2

end BrepBench.shell.sphere_opening_sealed
