import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.spherical_cap

/-- A spherical cap thickened outward, with a conical rim face. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened ⟨ball o 10, halfSpace (-zAxis) (-6)⟩ 2 0

def volume (_ : Unit) : Val :=
  let C : Surd := 3 / 5
  let R : Surd := 10
  let t : Surd := 2
  2 * π * (1 - C) * ((R + t) ^ 3 - R ^ 3) / 3

def area (_ : Unit) : Val :=
  let C : Surd := 3 / 5
  let R : Surd := 10
  let t : Surd := 2
  let S : Surd := 4 / 5
  2 * π * (1 - C) * ((R + t) ^ 2 + R ^ 2) + π * S * ((R + t) ^ 2 - R ^ 2)

end BrepBench.thicken.spherical_cap
