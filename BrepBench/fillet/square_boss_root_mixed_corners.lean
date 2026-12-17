import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.square_boss_root_mixed_corners

/-- A boss's root filleted, where the boss's vertical edges are filleted and the plate's are not. -/
def solid (_ : Unit) : Res Solid :=
  do
  let boss ← (block (vec 12 7 5) (vec 28 23 15)).filleted (atHeight 10) 3
  let root := fun (p : P3) => p.z = 5 && [p.x - 20, p.y - 15].all fun d => decide ((d * d - 65).sign < 0)
  (block o (vec 40 30 5) ∪ boss).filleted root 2

def volume (_ : Unit) : Val :=
  -- We use **Pappus's theorem**, with the centroid of the region the fillet fills `d` from the corner, times `4 - π`.
  let d := 2 * (10 - 3 * π) / 3
  8360 + 50 * π + 2 * π * (3 * (4 - π) + d)

def area (_ : Unit) : Val := 3340 + 64 * π + 10 * π ^ 2

end BrepBench.fillet.square_boss_root_mixed_corners
