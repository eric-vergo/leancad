import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.sweep.round_cornered_pipe

/-- A round pipe swept around a sharp corner with a rounded joint. -/
def solid (_ : Unit) : Res Solid :=
  let quarter := ball o 3 ∩ halfSpace (vec (-1) 0 0) 0 ∩ halfSpace (vec 0 1 0) 0
  .ok (Solid.cylinder (vec (-30) 0 0) o 3 ∪ Solid.cylinder o (vec 0 30 0) 3 ∪ quarter)

def volume (_ : Unit) : Val :=
  let r : Surd := 3
  let L : Surd := 60
  π * r ^ 2 * L - 4 / 3 * r ^ 3 + π / 3 * r ^ 3

def area (_ : Unit) : Val :=
  let r : Surd := 3
  let L : Surd := 60
  2 * π * r ^ 2 + 2 * π * (r * L) - 4 * r ^ 2 + π * r ^ 2

end BrepBench.sweep.round_cornered_pipe
