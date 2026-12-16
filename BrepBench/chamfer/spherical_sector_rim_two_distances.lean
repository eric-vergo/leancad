import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.spherical_sector_rim_two_distances

/-- A spherical sector whose rim is chamfered with two distances. -/
def solid (_ : Unit) : Res Solid :=
  (ball o 5 ∩ prim [(.cone o zAxis (ratio 16 9), false)] none).bevelled (fun _ => true) cones (.two 2 1)

def volume (_ : Unit) : Val := π * (50609 - 3156 * √11) / 1500

def area (_ : Unit) : Val :=
  let z₁ : Surd := 147 / 50 + 6 * √11 / 25
  let ρ₁ : Surd := 98 / 25 - 9 * √11 / 50
  40 * π - π * (4 / 5) * (5 ^ 2 - 3 ^ 2) - 2 * π * 5 * (z₁ - 3) + π * (12 / 5 + ρ₁) * √((ρ₁ - 12 / 5) ^ 2 + (z₁ - 9 / 5) ^ 2)

end BrepBench.chamfer.spherical_sector_rim_two_distances
