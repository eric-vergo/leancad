import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.hemisphere_shelled_outward_open_at_its_dome_by_a_half

/-- A hemisphere shelled outward by a half, open at its dome. -/
def solid (_ : Unit) : Res Solid := hemisphereOut 0.5

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1 / 2
  π * (R ^ 2 * t - t ^ 3 / 3)

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1 / 2
  π * R ^ 2 + π * (R ^ 2 - t ^ 2) + 2 * π * (R * t)

end BrepBench.shell.hemisphere_shelled_outward_open_at_its_dome_by_a_half
