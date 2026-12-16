import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.double_frustum_turned_rounds_deleted

/-- Two cone frustums base to base, the upper one rotated two radians about the axis, their ridge fillet deleted,
so that the two cones meet again. -/
def solid (_ : Unit) : Res Solid := do (← doubleFrustum).edited (without tori)

def volume (_ : Unit) : Val :=
  let h : Surd := 4
  let r₁ : Surd := 3
  let R : Surd := 5
  let r₂ : Surd := 2
  π * h * (r₁ ^ 2 + r₁ * R + R ^ 2) / 3 + π * h * (R ^ 2 + R * r₂ + r₂ ^ 2) / 3

def area (_ : Unit) : Val :=
  let r₁ : Surd := 3
  let R : Surd := 5
  let h : Surd := 4
  let r₂ : Surd := 2
  π * r₁ ^ 2 + π * (r₁ + R) * √((R - r₁) ^ 2 + h ^ 2) + π * (R + r₂) * √((R - r₂) ^ 2 + h ^ 2) + π * r₂ ^ 2

end BrepBench.edit.double_frustum_turned_rounds_deleted
