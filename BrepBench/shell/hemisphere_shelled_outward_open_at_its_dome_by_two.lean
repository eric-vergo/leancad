import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.shell.hemisphere_shelled_outward_open_at_its_dome_by_two

/-- A hemisphere shelled outward by 2, open at its dome. -/
def solid (_ : Unit) : Res Solid := hemisphereOut 2

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 2
  π * (R ^ 2 * t - t ^ 3 / 3)

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 2
  π * R ^ 2 + π * (R ^ 2 - t ^ 2) + 2 * π * (R * t)

end BrepBench.shell.hemisphere_shelled_outward_open_at_its_dome_by_two
