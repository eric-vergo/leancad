import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.hemisphere_rim_distance_1_angle_45

/-- A hemisphere's rim chamfered by a distance of 1 and an angle of 45°. -/
def solid (_ : Unit) : Res Solid := hemisphere.bevelled (atHeight 0) planes (bevel 1 45)

def volume (_ : Unit) : Val :=
  let d : Surd := 1
  let ρ₀ : Surd := 5 - d
  let s : Surd := -(ρ₀ / √2) + √(ρ₀ ^ 2 / 2 + 25 - ρ₀ ^ 2)
  let z₁ : Surd := s / √2
  let ρ₁ : Surd := ρ₀ + s / √2
  π * z₁ * (ρ₀ ^ 2 + ρ₀ * ρ₁ + ρ₁ ^ 2) / 3 + π * (25 * (5 - z₁) - (125 - z₁ ^ 3) / 3)

def area (_ : Unit) : Val :=
  let d : Surd := 1
  let ρ₀ : Surd := 5 - d
  let s : Surd := -(ρ₀ / √2) + √(ρ₀ ^ 2 / 2 + 25 - ρ₀ ^ 2)
  let ρ₁ : Surd := ρ₀ + s / √2
  let z₁ : Surd := s / √2
  π * ρ₀ ^ 2 + π * (ρ₀ + ρ₁) * s + 2 * π * 5 * (5 - z₁)

end BrepBench.chamfer.hemisphere_rim_distance_1_angle_45
