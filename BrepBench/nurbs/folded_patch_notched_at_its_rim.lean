import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.nurbs.folded_patch_notched_at_its_rim

/-- The solid under the patch `z = 1/2 + 3 x² / 10 + y / 10`, notched by a box at its rim. -/
def solid (_ : Unit) : Res Solid :=
  let patch := prim [(.trough (vec 0 0 (1 / 2)) (vec 1 0 0) (vec 0 (-3 / 101) (30 / 101)), true)] none
  .ok ((block (vec (9 / 100) 0 0) (vec 1 1 2) ∩ patch) \ block (vec (1 / 20) (-1) (-1)) (vec (1 / 2) (1 / 2) 3))

def volume (_ : Unit) : Val := 6004271 / 10000000 - 2276771 / 20000000

def area (_ : Unit) : Val :=
  -- The area of the floor, the eight walls and the patch. The patch contributes `∫ √(101 / 100 + 9 x² / 25) dx`,
  -- at half width up to `x = 1/2`.
  let on := fun (x : Surd) => let s := √(101 / 100 + 9 * x * x / 25); Val.ofSurd (x * s / 2) + 101 / 120 * ln ((3 * x / 5 + s) / √(101 / 100))
  (705 / 1000 + 26600692 / 10000000 : Surd) + on 1 - on (9 / 100) - (on (1 / 2) - on (9 / 100)) / 2

end BrepBench.nurbs.folded_patch_notched_at_its_rim
