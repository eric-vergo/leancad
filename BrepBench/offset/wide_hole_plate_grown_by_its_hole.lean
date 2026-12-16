import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.wide_hole_plate_grown_by_its_hole

/-- A plate with a wide hole, offset outward by the hole's radius. -/
def solid (_ : Unit) : Res Solid := (drilled 30 4 20).grown 20

def volume (_ : Unit) : Val :=
  let a : Surd := 60
  let b : Surd := 60
  let c : Surd := 4
  let d : Surd := 20
  let V₀ : Val := a * b * c + 2 * (a * b + b * c + c * a) * d + π * (a + b + c) * d ^ 2 + 4 * π * d ^ 3 / 3
  let ρ : Surd := 20
  let q : Surd := √(d ^ 2 - ρ ^ 2)
  V₀ - 2 * 2 * π * (d * ρ ^ 2 / 2 - ρ / 2 * (ρ * q + d ^ 2 * acos √(1 - (ρ / d) ^ 2)) + (d ^ 3 - q ^ 3) / 3)

def area (_ : Unit) : Val :=
  let a : Surd := 60
  let b : Surd := 60
  let c : Surd := 4
  let d : Surd := 20
  let A₀ : Val := 2 * (a * b + b * c + c * a) + 2 * π * (a + b + c) * d + 4 * π * d ^ 2
  let ρ : Surd := 20
  let φ : Val := acos √(1 - (ρ / d) ^ 2)
  A₀ - 2 * π * ρ ^ 2 + 2 * 2 * π * d * (ρ * φ - d * (1 - √(1 - (ρ / d) ^ 2)))

end BrepBench.offset.wide_hole_plate_grown_by_its_hole
