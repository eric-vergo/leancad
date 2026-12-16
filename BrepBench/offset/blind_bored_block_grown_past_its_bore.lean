import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.blind_bored_block_grown_past_its_bore

/-- A block with a deep blind bore, offset outward past the bore's radius. -/
def solid (_ : Unit) : Res Solid := (block (vec (-10) (-10) 0) (vec 10 10 10) \ drill 0 0 3 2 11).grown 4

def volume (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 20
  let c : Surd := 10
  let d : Surd := 4
  let V₀ : Val := a * b * c + 2 * (a * b + b * c + c * a) * d + π * (a + b + c) * d ^ 2 + 4 * π * d ^ 3 / 3
  let ρ : Surd := 3
  let q : Surd := √(d ^ 2 - ρ ^ 2)
  V₀ - 2 * π * (d * ρ ^ 2 / 2 - ρ / 2 * (ρ * q + d ^ 2 * acos √(1 - (ρ / d) ^ 2)) + (d ^ 3 - q ^ 3) / 3)

def area (_ : Unit) : Val :=
  let a : Surd := 20
  let b : Surd := 20
  let c : Surd := 10
  let d : Surd := 4
  let A₀ : Val := 2 * (a * b + b * c + c * a) + 2 * π * (a + b + c) * d + 4 * π * d ^ 2
  let ρ : Surd := 3
  let φ : Val := acos √(1 - (ρ / d) ^ 2)
  A₀ - π * ρ ^ 2 + 2 * π * d * (ρ * φ - d * (1 - √(1 - (ρ / d) ^ 2)))

end BrepBench.offset.blind_bored_block_grown_past_its_bore
