import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.bent_flange

/-- A bent sheet-metal flange thickened outside its bend. -/
def solid (_ : Unit) : Res Solid := do Sheet.thickened (← flange) 1 0

def volume (_ : Unit) : Val :=
  let w : Surd := 8
  let l : Surd := 10
  let t : Surd := 1
  let R : Surd := 2
  w * (2 * (l * t) + π * ((R + t) ^ 2 - R ^ 2) / 4)

def area (_ : Unit) : Val :=
  let l : Surd := 10
  let t : Surd := 1
  let R : Surd := 2
  let w : Surd := 8
  2 * (2 * (l * t) + π * ((R + t) ^ 2 - R ^ 2) / 4) + w * (4 * l + π * (2 * R + t) / 2 + 2 * t)

end BrepBench.thicken.bent_flange
