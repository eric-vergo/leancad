import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.ball_in_conical_seat_distance_2_angle_30

/-- A ball in a conical seat, the rim between them chamfered by a distance of 2 and an angle of 30°. -/
def solid (_ : Unit) : Res Solid := conicalSeat 2 30

def volume (_ : Unit) : Val :=
  let d : Surd := 2
  let ρ₀ : Surd := 4 + 2 * d / √5
  let z₀ : Surd := 3 + d / √5
  let u : Surd := -((2 * cosd 30 + sind 30) / √5)
  let w : Surd := (2 * sind 30 - cosd 30) / √5
  let k : Surd := ρ₀ * u + z₀ * w
  let s : Surd := -k - √(k ^ 2 + 25 - ρ₀ ^ 2 - z₀ ^ 2)
  let z₁ : Surd := z₀ + s * w
  let ρ₁ : Surd := ρ₀ + s * u
  let D : Surd := (ρ₀ - 4) * (z₁ - 3) - (z₀ - 3) * (ρ₁ - 4)
  π * 8 ^ 2 * 11 - π * 2 * (4 ^ 2 + 4 * 8 + 8 ^ 2) / 3 + π * 2 ^ 2 * (3 * 5 - 2) / 3 + π * D * (4 + ρ₀ + ρ₁) / 3 - (π * (25 * (z₁ - 3) - (z₁ ^ 3 - 27) / 3) - π * (z₁ - 3) * (4 ^ 2 + 4 * ρ₁ + ρ₁ ^ 2) / 3)

def area (_ : Unit) : Val :=
  let d : Surd := 2
  let ρ₀ : Surd := 4 + 2 * d / √5
  let z₀ : Surd := 3 + d / √5
  let u : Surd := -((2 * cosd 30 + sind 30) / √5)
  let w : Surd := (2 * sind 30 - cosd 30) / √5
  let k : Surd := ρ₀ * u + z₀ * w
  let s : Surd := -k - √(k ^ 2 + 25 - ρ₀ ^ 2 - z₀ ^ 2)
  let z₁ : Surd := z₀ + s * w
  let ρ₁ : Surd := ρ₀ + s * u
  π * 8 ^ 2 + 2 * π * 8 * 11 + π * (8 + 4) * √20 + 2 * π * 5 * (5 - 3) - π * (4 + ρ₀) * d - 2 * π * 5 * (z₁ - 3) + π * (ρ₀ + ρ₁) * s

end BrepBench.chamfer.ball_in_conical_seat_distance_2_angle_30
