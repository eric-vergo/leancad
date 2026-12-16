import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.elliptic_hole_rim

/-- An elliptic hole through a plate, its upper rim filleted with radius 1. -/
def solid (_ : Unit) : Res Solid :=
  let plate := block (vec (-15) (-10) 0) (vec 15 10 4) \ prim [(.tube o (vec 6 0 0) (vec 0 3 0), false), (.plane zAxis 5, false), (.plane (-zAxis) 1, false)]
    (some ⟨(-6, -3, -1), (6, 3, 5)⟩)
  plate.filleted (fun p => p.z == 4 && p.x.abs.lt 7 && p.y.abs.lt 4) 1

def volume (_ : Unit) : Val := 2400 - 72 * π - ((1 - π / 4) * oval 6 3 + 2 * π * (5 / 6 - π / 4))

def area (_ : Unit) : Val := 1600 - 36 * π + 4 * oval 6 3 - 2 * oval 6 3 - π + π / 2 * oval 6 3 + 2 * π * (π / 2 - 1)

end BrepBench.fillet.elliptic_hole_rim
