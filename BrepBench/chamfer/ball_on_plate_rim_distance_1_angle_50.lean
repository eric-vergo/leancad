import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.ball_on_plate_rim_distance_1_angle_50

/-- A ball on a plate, the concave edge between them chamfered by a distance of 1 and an angle of 50°. -/
def solid (_ : Unit) : Res Solid := ballRim 1 50

def volume (_ : Unit) : Val :=
  let d : Surd := 1
  let ρ₀ : Surd := 5 + d
  let s : Surd := ρ₀ * cosd 50 - √(ρ₀ ^ 2 * cosd 50 ^ 2 - (ρ₀ ^ 2 - 25))
  let z₁ : Surd := s * sind 50
  let ρ₁ : Surd := ρ₀ - s * cosd 50
  384 * π + 250 * π / 3 + π * z₁ * (ρ₀ ^ 2 + ρ₀ * ρ₁ + ρ₁ ^ 2) / 3 - π * (25 * z₁ - z₁ ^ 3 / 3)

def area (_ : Unit) : Val :=
  let d : Surd := 1
  let ρ₀ : Surd := 5 + d
  let s : Surd := ρ₀ * cosd 50 - √(ρ₀ ^ 2 * cosd 50 ^ 2 - (ρ₀ ^ 2 - 25))
  let z₁ : Surd := s * sind 50
  let ρ₁ : Surd := ρ₀ - s * cosd 50
  249 * π - π * (ρ₀ ^ 2 - 25) - 2 * π * 5 * z₁ + π * (ρ₀ + ρ₁) * s

end BrepBench.chamfer.ball_on_plate_rim_distance_1_angle_50
