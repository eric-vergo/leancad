import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.spline.rational_spheroid

/-- A prolate spheroid whose half-profile is made of two quarters of the ellipse `x²/36 + z²/100 = 1`. -/
def solid (_ : Unit) : Res Solid := .ok (spheroid 6 10)

def volume (_ : Unit) : Val :=
  let a : Surd := 10
  let b : Surd := 6
  4 * π * a * b ^ 2 / 3

def area (_ : Unit) : Val := 72 * π + 150 * π * (π / 2 - acos (4 / 5))

end BrepBench.spline.rational_spheroid
