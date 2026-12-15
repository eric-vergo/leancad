import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.wide_sector_rim_distance_3_angle_20

/-- A wide spherical sector's rim chamfered by a distance of 3 and an angle of 20°. -/
def solid (_ : Unit) : Res Solid := ballSector (ratio 144 25) 3 20

def volume (_ : Unit) : Val :=
  let d : Surd := 3
  let S : Surd := 12 / 13
  let ρ₀ : Surd := (5 - d) * S
  let C : Surd := 5 / 13
  let z₀ : Surd := (5 - d) * C
  let s : Surd := -((5 - d) * cosd 20) + √((5 - d) ^ 2 * cosd 20 ^ 2 + 25 - (5 - d) ^ 2)
  let z₁ : Surd := z₀ + s * (C * cosd 20 + S * sind 20)
  let ρ₁ : Surd := ρ₀ + s * (S * cosd 20 - C * sind 20)
  π * ρ₀ ^ 2 * z₀ / 3 + π * (z₁ - z₀) * (ρ₀ ^ 2 + ρ₀ * ρ₁ + ρ₁ ^ 2) / 3 + π * (25 * (5 - z₁) - (125 - z₁ ^ 3) / 3)

def area (_ : Unit) : Val :=
  let d : Surd := 3
  let S : Surd := 12 / 13
  let ρ₀ : Surd := (5 - d) * S
  let s : Surd := -((5 - d) * cosd 20) + √((5 - d) ^ 2 * cosd 20 ^ 2 + 25 - (5 - d) ^ 2)
  let C : Surd := 5 / 13
  let ρ₁ : Surd := ρ₀ + s * (S * cosd 20 - C * sind 20)
  let z₀ : Surd := (5 - d) * C
  let z₁ : Surd := z₀ + s * (C * cosd 20 + S * sind 20)
  π * ρ₀ * (5 - d) + π * (ρ₀ + ρ₁) * s + 2 * π * 5 * (5 - z₁)

end BrepBench.chamfer.wide_sector_rim_distance_3_angle_20
