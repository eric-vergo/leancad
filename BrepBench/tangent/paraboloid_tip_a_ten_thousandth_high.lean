import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.paraboloid_tip_a_ten_thousandth_high

/-- A paraboloid's tip, a ten-thousandth high. -/
def solid (_ : Unit) : Res Solid := .ok (quadric 0 8 0 0 8 ∩ halfSpace zAxis 0.0001)

def volume (_ : Unit) : Val :=
  let h : Surd := 0.0001
  4 * π * h ^ 2

def area (_ : Unit) : Val :=
  let h : Surd := 0.0001
  8 * π * h + 32 * π / 3 * ((1 + h / 2) * √(1 + h / 2) - 1)

end BrepBench.tangent.paraboloid_tip_a_ten_thousandth_high
