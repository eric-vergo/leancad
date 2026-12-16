import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.elliptic_cylinder_rim

/-- An elliptic cylinder with its top rim rounded by 2. -/
def solid (_ : Unit) : Res Solid :=
  (prim [(.tube o (vec 10 0 0) (vec 0 6 0), false), (.plane zAxis 8, false), (.plane (-zAxis) 0, false)] (some ⟨(-10, -6, 0), (10, 6, 8)⟩)).filleted
    (atHeight 8) 2

def volume (_ : Unit) : Val :=
  let r : Surd := 2
  480 * π - ((r * r) * (1 - π / 4) * oval 10 6 - (2 * r * r * r) * π * (5 / 6 - π / 4))

def area (_ : Unit) : Val :=
  let r : Surd := 2
  let l := oval 10 6
  -- The top is less by `r L - π r²` and the wall by `r L`; the round is a quarter turn long, its middle `2 r / π` from the ball's.
  120 * π + 8 * l - (2 * r) * l + (r * r) * π + r * (π / 2) * l - (2 * r * r) * π * (π / 2 - 1)

end BrepBench.fillet.elliptic_cylinder_rim
