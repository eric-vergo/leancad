import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.fillet.rib_end_rounded_a_hair_under_half_its_width

/-- A rib's end rounded on both edges to a hair under half its width. -/
def solid (_ : Unit) : Res Solid := (block o (vec 4 8 5)).filleted (fun p => p.y = 8 && (p.x = 0 || p.x = 4)) 1.99999995

def volume (_ : Unit) : Val :=
  let w : Surd := 4
  let L : Surd := 8
  let h : Surd := 5
  let r : Surd := 2 - 5 * (1 / 100000000)
  w * L * h - 2 * (1 - π / 4) * r ^ 2 * h

def area (_ : Unit) : Val :=
  let w : Surd := 4
  let L : Surd := 8
  let r : Surd := 2 - 5 * (1 / 100000000)
  let h : Surd := 5
  2 * (w * L - 2 * (1 - π / 4) * r ^ 2) + 2 * (L - r) * h + w * h + (w - 2 * r) * h + π * (r * h)

end BrepBench.fillet.rib_end_rounded_a_hair_under_half_its_width
