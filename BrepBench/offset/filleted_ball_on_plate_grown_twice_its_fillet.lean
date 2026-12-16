import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.filleted_ball_on_plate_grown_twice_its_fillet

/-- A sphere set into a plate with a filleted root, offset outward by twice the fillet's radius. -/
def solid (_ : Unit) : Res Solid := do (← ballOnPlate 1.5).grown 3

def volume (_ : Unit) : Val :=
  let d : Surd := 3
  let R : Surd := 3 + d
  64 * π * (2 + 2 * d) + 2 * π * ((8 + d) ^ 2 - 64) + 4 * π * (2 * π * d ^ 2 + d ^ 3 / 3) + 16 * π * (3 * R - 4) / 3

def area (_ : Unit) : Val :=
  let d : Surd := 3
  let R : Surd := 3 + d
  let ρ₀ : Surd := √(R ^ 2 - (d - 1) ^ 2)
  64 * π + 4 * π * d * (4 * π + d) + 4 * π * (8 + d) + π * (64 - ρ₀ ^ 2) + 2 * π * R * 4

end BrepBench.offset.filleted_ball_on_plate_grown_twice_its_fillet
