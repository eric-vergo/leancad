import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.feature.post_up_to_dome

/-- A post extruded up to the inside of a hollow dome. -/
def solid (_ : Unit) : Res Solid :=
  let dome := drill 0 0 20 (-2) 0 ∪ ((ball o 20 \ ball o 18) ∩ halfSpace (-zAxis) 0)
  .ok (dome ∪ (drill 0 0 3 0 19 ∩ ball o 18))

def volume (_ : Unit) : Val :=
  let R : Surd := 20
  let T : Surd := 2
  let ρ : Surd := 18
  let p : Surd := 3
  let q : Surd := √(ρ ^ 2 - p ^ 2)
  π * R ^ 2 * T + 2 / 3 * π * (R ^ 3 - ρ ^ 3) + 2 / 3 * π * (ρ ^ 3 - q ^ 3)

def area (_ : Unit) : Val :=
  let R : Surd := 20
  let T : Surd := 2
  let ρ : Surd := 18
  let p : Surd := 3
  let q : Surd := √(ρ ^ 2 - p ^ 2)
  π * R ^ 2 + 2 * π * (R * T) + 2 * π * R ^ 2 + π * (ρ ^ 2 - p ^ 2) + 2 * π * ρ ^ 2 - 2 * π * ρ * (ρ - q) + 2 * π * (p * q)

end BrepBench.feature.post_up_to_dome
