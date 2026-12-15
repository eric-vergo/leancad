import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.capped_frustum_rim_distance_2_angle_45

/-- A frustum capped by a ball, its rim chamfered by a distance of 2 and an angle of 45°. -/
def solid (_ : Unit) : Res Solid := cappedFrustum 2 45

def volume (_ : Unit) : Val :=
  let d : Surd := 2
  let ρ₀ : Surd := 4 - 2 * d / √13
  let u : Surd := (2 * cosd 45 - 3 * sind 45) / √13
  let z₀ : Surd := 3 - 3 * d / √13
  let w : Surd := (3 * cosd 45 + 2 * sind 45) / √13
  let k : Surd := ρ₀ * u + z₀ * w
  let s : Surd := -k + √(k ^ 2 + 25 - ρ₀ ^ 2 - z₀ ^ 2)
  let ρ₁ : Surd := ρ₀ + s * u
  let z₁ : Surd := z₀ + s * w
  let D : Surd := (ρ₁ - 4) * (z₀ - 3) - (z₁ - 3) * (ρ₀ - 4)
  π * 3 * (2 ^ 2 + 2 * 4 + 4 ^ 2) / 3 + π * 2 ^ 2 * (3 * 5 - 2) / 3 - π * D * (4 + ρ₀ + ρ₁) / 3 - (π * (25 * (z₁ - 3) - (z₁ ^ 3 - 27) / 3) - π * (z₁ - 3) * (4 ^ 2 + 4 * ρ₁ + ρ₁ ^ 2) / 3)

def area (_ : Unit) : Val :=
  let d : Surd := 2
  let ρ₀ : Surd := 4 - 2 * d / √13
  let z₀ : Surd := 3 - 3 * d / √13
  let u : Surd := (2 * cosd 45 - 3 * sind 45) / √13
  let w : Surd := (3 * cosd 45 + 2 * sind 45) / √13
  let k : Surd := ρ₀ * u + z₀ * w
  let s : Surd := -k + √(k ^ 2 + 25 - ρ₀ ^ 2 - z₀ ^ 2)
  let z₁ : Surd := z₀ + s * w
  let ρ₁ : Surd := ρ₀ + s * u
  π * 2 ^ 2 + π * (2 + 4) * √13 + 2 * π * 5 * 2 - π * (ρ₀ + 4) * d - 2 * π * 5 * (z₁ - 3) + π * (ρ₀ + ρ₁) * s

end BrepBench.chamfer.capped_frustum_rim_distance_2_angle_45
