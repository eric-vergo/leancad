import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.ice_cream_cone

/-- An ice-cream cone. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 15 ∪ frustum (vec 0 0 (-9)) (vec 0 0 (-25)) 12 0)

def volume (_ : Unit) : Val :=
  let ρ : Surd := 12
  let R : Surd := 15
  let h : Surd := 6
  π * ρ ^ 2 * 16 / 3 + 4 * π * R ^ 3 / 3 - π * h ^ 2 * (3 * R - h) / 3

def area (_ : Unit) : Val :=
  let ρ : Surd := 12
  let s : Surd := 20
  let R : Surd := 15
  let h : Surd := 6
  π * ρ * s + 4 * π * R ^ 2 - 2 * π * (R * h)

end BrepBench.tangent.ice_cream_cone
