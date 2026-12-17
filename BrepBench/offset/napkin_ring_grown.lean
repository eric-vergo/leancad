import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.offset.napkin_ring_grown

/-- A napkin ring offset outward by 1. -/
def solid (_ : Unit) : Res Solid := (ball o 5 \ drill 0 0 3 (-6) 6).grown 1

def volume (_ : Unit) : Val :=
  let h : Surd := 8
  let R : Surd := 5
  let d : Surd := 1
  let r : Surd := 3
  let θ : Val := acos (1 / √(1 + (4 / 3) ^ 2))
  π * h ^ 3 / 6 + 2 * π * (2 * ((R + d) ^ 3 - R ^ 3) * √(1 - (1 / √(1 + (4 / 3) ^ 2)) ^ 2) / 3 + h * (2 * (r * d) - d ^ 2) / 2 + r * (π - θ) * d ^ 2 - 2 * d ^ 3 * √(1 - (1 / √(1 + (4 / 3) ^ 2)) ^ 2) / 3)

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let d : Surd := 1
  let r : Surd := 3
  let h : Surd := 8
  let θ : Val := acos (1 / √(1 + (4 / 3) ^ 2))
  2 * π * (2 * (R + d) ^ 2 * √(1 - (1 / √(1 + (4 / 3) ^ 2)) ^ 2) + (r - d) * h + 2 * r * (π - θ) * d - 2 * d ^ 2 * √(1 - (1 / √(1 + (4 / 3) ^ 2)) ^ 2))

end BrepBench.offset.napkin_ring_grown
