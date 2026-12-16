import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fill.coons_patch_of_four_lines

/-- The solid under a patch bounded by four lines, `z = 5 + x y / 10` over a square of side 10. -/
def solid (_ : Unit) : Res Solid :=
  let patch := prim [(.saddle (vec 5 5 (15 / 2)) (vec 5 0 (5 / 2)) (vec 0 5 (5 / 2)) (vec 0 0 (5 / 2)), false)] none
  .ok (block (vec 0 0 0) (vec 10 10 20) ∩ patch)

def volume (_ : Unit) : Val := 750

def area (_ : Unit) : Val := 400 + 100 * domed 1 1 1

end BrepBench.fill.coons_patch_of_four_lines
