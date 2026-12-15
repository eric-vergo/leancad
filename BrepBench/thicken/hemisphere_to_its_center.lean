import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.thicken.hemisphere_to_its_center

/-- A hemispherical sheet thickened to its center. -/
def solid (_ : Unit) : Res Solid := Sheet.thickened ⟨ball o 5, halfSpace (-zAxis) 0⟩ 0 5

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  2 * π * R ^ 3 / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  2 * π * R ^ 2 + π * R ^ 2

end BrepBench.thicken.hemisphere_to_its_center
