import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.sphere_open_at_a_cap

/-- A sphere cut by a plane and shelled open at the cut, where the rim meets the walls obliquely. -/
def solid (_ : Unit) : Res Solid := (ball o 5 ∩ halfSpace zAxis 3).shell 1 (facing zAxis 3)

def volume (_ : Unit) : Val :=
  let h : Surd := 3
  π * (9 * h + 122 / 3)

def area (_ : Unit) : Val :=
  let h : Surd := 3
  2 * π * 5 * (h + 5) + 2 * π * 4 * (h + 4) + 9 * π

end BrepBench.shell.sphere_open_at_a_cap
