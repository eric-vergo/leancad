import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.pole_cap_a_ten_thousandth_high

/-- A spherical cap a ten-thousandth high, around the pole. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 ∩ halfSpace (vec 0 0 (-1)) (-4.9999))

def volume (_ : Unit) : Val :=
  let h : Surd := 1 / 10000
  let R : Surd := 5
  π * h ^ 2 * (3 * R - h) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := 1 / 10000
  2 * π * (R * h) + π * (2 * (R * h) - h ^ 2)

end BrepBench.tangent.pole_cap_a_ten_thousandth_high
