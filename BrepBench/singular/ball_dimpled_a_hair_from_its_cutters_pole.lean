import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.ball_dimpled_a_hair_from_its_cutters_pole

/-- A sphere dimpled by a small sphere, the dimple's rim a hair's breadth from the small sphere's pole. -/
def solid (_ : Unit) : Res Solid :=
  -- The dimple's centre is 10.4 from the origin, at 120° azimuth and 5.501 high.
  let rho := sqrt (10.4 * 10.4 - 5.501 * 5.501)
  let (c, s) := degrees 120
  .ok (ball o 10 \ ball (vec (rho * c) (rho * s) 5.501) 0.8)

def volume (_ : Unit) : Val :=
  let R : Surd := 10
  let h₁ : Surd := 3 / 130
  let h₂ : Surd := 49 / 130
  let r : Surd := 4 / 5
  4 * π * R ^ 3 / 3 - π * h₁ ^ 2 * (3 * R - h₁) / 3 - π * h₂ ^ 2 * (3 * r - h₂) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 10
  let h₁ : Surd := 3 / 130
  let r : Surd := 4 / 5
  let h₂ : Surd := 49 / 130
  4 * π * R ^ 2 - 2 * π * R * h₁ + 2 * π * r * h₂

end BrepBench.singular.ball_dimpled_a_hair_from_its_cutters_pole
