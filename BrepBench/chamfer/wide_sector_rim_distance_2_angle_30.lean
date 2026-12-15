import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.wide_sector_rim_distance_2_angle_30

/-- A wide spherical sector's rim chamfered by a distance of 2 and an angle of 30°. -/
def solid (_ : Unit) : Res Solid := ballSector (ratio 144 25) 2 30

def volume (_ : Unit) : Val :=
  let d : Surd := 2
  let S : Surd := 12 / 13
  let ρ₀ : Surd := (5 - d) * S
  let C : Surd := 5 / 13
  let z₀ : Surd := (5 - d) * C
  let s : Surd := -((5 - d) * cosd 30) + √((5 - d) ^ 2 * cosd 30 ^ 2 + 25 - (5 - d) ^ 2)
  let z₁ : Surd := z₀ + s * (C * cosd 30 + S * sind 30)
  let ρ₁ : Surd := ρ₀ + s * (S * cosd 30 - C * sind 30)
  π * ρ₀ ^ 2 * z₀ / 3 + π * (z₁ - z₀) * (ρ₀ ^ 2 + ρ₀ * ρ₁ + ρ₁ ^ 2) / 3 + π * (25 * (5 - z₁) - (125 - z₁ ^ 3) / 3)

def area (_ : Unit) : Val :=
  let d : Surd := 2
  let S : Surd := 12 / 13
  let ρ₀ : Surd := (5 - d) * S
  let s : Surd := -((5 - d) * cosd 30) + √((5 - d) ^ 2 * cosd 30 ^ 2 + 25 - (5 - d) ^ 2)
  let C : Surd := 5 / 13
  let ρ₁ : Surd := ρ₀ + s * (S * cosd 30 - C * sind 30)
  let z₀ : Surd := (5 - d) * C
  let z₁ : Surd := z₀ + s * (C * cosd 30 + S * sind 30)
  π * ρ₀ * (5 - d) + π * (ρ₀ + ρ₁) * s + 2 * π * 5 * (5 - z₁)

end BrepBench.chamfer.wide_sector_rim_distance_2_angle_30
