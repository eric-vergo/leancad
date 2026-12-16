import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.elliptic_boss_root

/-- An elliptic boss on a plate, its root filleted with radius 2. -/
def solid (_ : Unit) : Res Solid :=
  let boss := prim [(.tube o (vec 10 0 0) (vec 0 6 0), false), (.plane zAxis 10, false), (.plane (-zAxis) (-2), false)] (some ⟨(-10, -6, 2), (10, 6, 10)⟩)
  (block (vec (-20) (-15) 0) (vec 20 15 4) ∪ boss).filleted (fun p => p.z == 4 && p.x.abs.lt 15 && p.y.abs.lt 10) 2

def volume (_ : Unit) : Val :=
  let r : Surd := 2
  4800 + 360 * π + (r * r) * (1 - π / 4) * oval 10 6 + (2 * r * r * r) * π * (5 / 6 - π / 4)

def area (_ : Unit) : Val :=
  let r : Surd := 2
  let l := oval 10 6
  -- We take the plate and the boss's wall, less `r L + π r²` and `r L` respectively, and add the fillet.
  2960 + 6 * l - (2 * r) * l - (r * r) * π + r * (π / 2) * l + (2 * r * r) * π * (π / 2 - 1)

end BrepBench.fillet.elliptic_boss_root
