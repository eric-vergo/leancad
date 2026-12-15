import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.wide_sector_rim_distance_1_angle_45

/-- A wide spherical sector's rim chamfered by a distance of 1 and an angle of 45°. -/
def solid (_ : Unit) : Res Solid := ballSector (ratio 144 25) 1 45

def volume (_ : Unit) : Val :=
  let d : Surd := 1
  let S : Surd := 12 / 13
  let ρ₀ : Surd := (5 - d) * S
  let C : Surd := 5 / 13
  let z₀ : Surd := (5 - d) * C
  let s : Surd := -((5 - d) * cosd 45) + √((5 - d) ^ 2 * cosd 45 ^ 2 + 25 - (5 - d) ^ 2)
  let z₁ : Surd := z₀ + s * (C * cosd 45 + S * sind 45)
  let ρ₁ : Surd := ρ₀ + s * (S * cosd 45 - C * sind 45)
  π * ρ₀ ^ 2 * z₀ / 3 + π * (z₁ - z₀) * (ρ₀ ^ 2 + ρ₀ * ρ₁ + ρ₁ ^ 2) / 3 + π * (25 * (5 - z₁) - (125 - z₁ ^ 3) / 3)

def area (_ : Unit) : Val :=
  let d : Surd := 1
  let S : Surd := 12 / 13
  let ρ₀ : Surd := (5 - d) * S
  let s : Surd := -((5 - d) * cosd 45) + √((5 - d) ^ 2 * cosd 45 ^ 2 + 25 - (5 - d) ^ 2)
  let C : Surd := 5 / 13
  let ρ₁ : Surd := ρ₀ + s * (S * cosd 45 - C * sind 45)
  let z₀ : Surd := (5 - d) * C
  let z₁ : Surd := z₀ + s * (C * cosd 45 + S * sind 45)
  π * ρ₀ * (5 - d) + π * (ρ₀ + ρ₁) * s + 2 * π * 5 * (5 - z₁)

end BrepBench.chamfer.wide_sector_rim_distance_1_angle_45
