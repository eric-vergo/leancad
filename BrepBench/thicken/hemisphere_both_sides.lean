import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.hemisphere_both_sides

/-- A hemispherical sheet thickened to both sides. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened ⟨ball o 5, halfSpace (-zAxis) 0⟩ 1 1

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  2 * π * ((R + t) ^ 3 - (R - t) ^ 3) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let t : Surd := 1
  2 * π * ((R + t) ^ 2 + (R - t) ^ 2) + π * ((R + t) ^ 2 - (R - t) ^ 2)

end BrepBench.thicken.hemisphere_both_sides
