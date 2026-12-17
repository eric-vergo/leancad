import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.filleted_cone_boss_grown_twice_its_fillet

/-- A filleted cone boss offset outward by twice its fillet's radius. -/
def solid (_ : Unit) : Res Solid := do (← coneBoss 1.5).grown 3

def volume (_ : Unit) : Val :=
  let d : Surd := 3
  let z₁ : Surd := 6 + d / √5
  let ρ₀ : Surd := 1 + (6 - d + d * √5) / 2
  let ρ₁ : Surd := 1 + 2 * d / √5
  let y : Surd := d / √5
  64 * π * (2 + 2 * d) + 2 * π * ((8 + d) ^ 2 - 64) + 4 * π * (2 * π * d ^ 2 + d ^ 3 / 3) + π * (z₁ - d) * (ρ₀ ^ 2 + ρ₀ * ρ₁ + ρ₁ ^ 2) / 3 + π * ((1 + d ^ 2) * (d - y) - (d ^ 3 - y ^ 3) / 3 + d ^ 2 * acos (1 / √5) - 2 * (d * y) / √5)

def area (_ : Unit) : Val :=
  let d : Surd := 3
  let ρ₀ : Surd := 1 + (6 - d + d * √5) / 2
  let ρ₁ : Surd := 1 + 2 * d / √5
  let z₁ : Surd := 6 + d / √5
  64 * π + 4 * π * d * (4 * π + d) + 4 * π * (8 + d) + π * (64 - ρ₀ ^ 2) + π * (ρ₀ + ρ₁) * (z₁ - d) * √5 / 2 + 2 * π * d * (acos (1 / √5) + d * (1 - 1 / √5)) + π

end BrepBench.offset.filleted_cone_boss_grown_twice_its_fillet
