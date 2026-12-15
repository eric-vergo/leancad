import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.pan_thickened_three_times_its_bend

/-- A pan with a tight bend thickened inward by three times the bend's radius. -/
def solid (_ : Unit) : Res Solid := do Sheet.thickened (← openCup 5 1 8) 0 3

def volume (_ : Unit) : Val :=
  let c : Surd := 5
  let a : Surd := 0
  let t : Surd := 3
  let r : Surd := 1
  let R : Surd := c + r
  let w : Surd := R - t
  let H : Surd := 8
  π * (c ^ 2 - a ^ 2) * t + π * (R ^ 2 - w ^ 2) * (H - r) - π * (c ^ 2 - w ^ 2) * (t - r) + π ^ 2 * r ^ 2 * c / 2 + 2 * π * r ^ 3 / 3

def area (_ : Unit) : Val :=
  let c : Surd := 5
  let a : Surd := 0
  let r : Surd := 1
  let R : Surd := c + r
  let H : Surd := 8
  let t : Surd := 3
  let w : Surd := R - t
  π * (c ^ 2 - a ^ 2) + π ^ 2 * (r * c) + 2 * π * r ^ 2 + 2 * π * R * (H - r) + π * (w ^ 2 - a ^ 2) + 2 * π * w * (H - t) + π * (R ^ 2 - w ^ 2)

end BrepBench.thicken.pan_thickened_three_times_its_bend
