import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.narrow_sector_rim_distance_2_angle_45

/-- A narrow spherical sector's rim chamfered by a distance of 2 and an angle of 45°. -/
def solid (_ : Unit) : Res Solid := ballSector (ratio 9 16) 2 45

def volume (_ : Unit) : Val :=
  let d : Surd := 2
  let S : Surd := 3 / 5
  let ρ₀ : Surd := (5 - d) * S
  let C : Surd := 4 / 5
  let z₀ : Surd := (5 - d) * C
  let s : Surd := -((5 - d) * cosd 45) + √((5 - d) ^ 2 * cosd 45 ^ 2 + 25 - (5 - d) ^ 2)
  let z₁ : Surd := z₀ + s * (C * cosd 45 + S * sind 45)
  let ρ₁ : Surd := ρ₀ + s * (S * cosd 45 - C * sind 45)
  π * ρ₀ ^ 2 * z₀ / 3 + π * (z₁ - z₀) * (ρ₀ ^ 2 + ρ₀ * ρ₁ + ρ₁ ^ 2) / 3 + π * (25 * (5 - z₁) - (125 - z₁ ^ 3) / 3)

def area (_ : Unit) : Val :=
  let d : Surd := 2
  let S : Surd := 3 / 5
  let ρ₀ : Surd := (5 - d) * S
  let s : Surd := -((5 - d) * cosd 45) + √((5 - d) ^ 2 * cosd 45 ^ 2 + 25 - (5 - d) ^ 2)
  let C : Surd := 4 / 5
  let ρ₁ : Surd := ρ₀ + s * (S * cosd 45 - C * sind 45)
  let z₀ : Surd := (5 - d) * C
  let z₁ : Surd := z₀ + s * (C * cosd 45 + S * sind 45)
  π * ρ₀ * (5 - d) + π * (ρ₀ + ρ₁) * s + 2 * π * 5 * (5 - z₁)

end BrepBench.chamfer.narrow_sector_rim_distance_2_angle_45
