import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.bored_frustum_sealed_below_its_opening

/-- A bored cone frustum shelled open at its top, its annular cavity sealed off below the opening. -/
def solid (_ : Unit) : Res Solid := (frustum o (vec 0 0 4) 6 3 \ drill 0 0 1 (-1) 5).shell 1 top

def volume (_ : Unit) : Val := 84 * π - 4 * π - 128 * π / 9

def area (_ : Unit) : Val :=
  let R : Surd := 6
  let r : Surd := 3
  let s : Surd := 5
  let b : Surd := 1
  let H : Surd := 4
  π * (R + r) * s + π * (R ^ 2 - b ^ 2) + π * (r ^ 2 - b ^ 2) + 2 * π * (b * H) + π * (4 ^ 2 - 2 ^ 2) + 2 * π * 2 * 8 / 3 + π * (4 + 2) * 10 / 3

end BrepBench.shell.bored_frustum_sealed_below_its_opening
