import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.chamfer.lens_rim_two_distances

/-- A lens of two spheres whose rim is chamfered with two distances. -/
def solid (_ : Unit) : Res Solid :=
  let upper := fun s => match s with | .sphere c _ => c.z.sign < 0 | _ => false
  (ball (vec 0 0 3) 5 ∩ ball (vec 0 0 (-3)) 5).bevelled (fun _ => true) upper (.two 2 1)

def volume (_ : Unit) : Val := π * (1313581 + 1836 * √11 - 13776 * √6 - 33156 * √66) / 37500

def area (_ : Unit) : Val :=
  let z₁ : Surd := 3 / 50 - 6 * √11 / 25
  let z₂ : Surd := 16 * √6 / 25 - 6 / 25
  let ρ₁ : Surd := 98 / 25 - 9 * √11 / 50
  let ρ₂ : Surd := 92 / 25 - 12 * √6 / 25
  40 * π - 2 * π * 5 * (-z₁) - 2 * π * 5 * z₂ + π * (ρ₁ + ρ₂) * √((ρ₂ - ρ₁) ^ 2 + (z₂ - z₁) ^ 2)

end BrepBench.chamfer.lens_rim_two_distances
