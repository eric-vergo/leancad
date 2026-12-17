import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.narrow_cup_thickened_twice_its_bend

/-- A narrow cup-shaped sheet thickened inward by twice its bend's radius. -/
def solid (_ : Unit) : Res Solid := do Sheet.thickened (← openCup 3 2 10) 0 4

def volume (_ : Unit) : Val :=
  let c : Surd := 3
  let a : Surd := 0
  let t : Surd := 4
  let r : Surd := 2
  let R : Surd := c + r
  let w : Surd := R - t
  let H : Surd := 10
  π * (c ^ 2 - a ^ 2) * t + π * (R ^ 2 - w ^ 2) * (H - r) - π * (c ^ 2 - w ^ 2) * (t - r) + π ^ 2 * r ^ 2 * c / 2 + 2 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let c : Surd := 3
  let a : Surd := 0
  let r : Surd := 2
  let R : Surd := c + r
  let H : Surd := 10
  let t : Surd := 4
  let w : Surd := R - t
  π * (c ^ 2 - a ^ 2) + π ^ 2 * (r * c) + 2 * π * r ^ 2 + 2 * π * R * (H - r) + π * (w ^ 2 - a ^ 2) + 2 * π * w * (H - t) + π * (R ^ 2 - w ^ 2)

end BrepBench.thicken.narrow_cup_thickened_twice_its_bend
