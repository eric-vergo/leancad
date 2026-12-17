import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.bent_flange_past_its_bend

/-- A bent sheet thickened on the inside of its bend, past the bend's radius. -/
def solid (_ : Unit) : Res Solid := do Sheet.thickened (← flange) 0 3

def volume (_ : Unit) : Val :=
  let w : Surd := 8
  let l : Surd := 10
  let t : Surd := 3
  let R : Surd := 2
  w * (2 * (l * t) - (t - R) ^ 2 + π * R ^ 2 / 4)

def area (_ : Unit) : Val :=
  let l : Surd := 10
  let t : Surd := 3
  let R : Surd := 2
  let w : Surd := 8
  2 * (2 * (l * t) - (t - R) ^ 2 + π * R ^ 2 / 4) + w * (4 * l + 2 * R + π * R / 2)

end BrepBench.thicken.bent_flange_past_its_bend
