import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.hemisphere_open

/-- A hemisphere shelled open at its flat face into a bowl. -/
def solid (_ : Unit) : Res Solid := (ball o 5 ∩ halfSpace zAxis 0).shell 1 (facing zAxis 0)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  2 * π * (R ^ 3 - (R - t) ^ 3) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  2 * π * R ^ 2 + 2 * π * (R - t) ^ 2 + π * (R ^ 2 - (R - t) ^ 2)

end BrepBench.shell.hemisphere_open
