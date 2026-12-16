import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.geometry.oblate_spheroid

/-- An oblate spheroid. -/
def solid (_ : Unit) : Res Solid := .ok (spheroid 6 3)

def volume (_ : Unit) : Val :=
  let a : Surd := 6
  let c : Surd := 3
  4 * π * a ^ 2 * c / 3

def area (_ : Unit) : Val := 72 * π + 12 * √3 * π * ln (2 + √3)

end BrepBench.geometry.oblate_spheroid
