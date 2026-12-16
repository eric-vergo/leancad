import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.crossed_cylinders_a_hair_deep_united

/-- Two crossed cylinders that overlap by five millionths. -/
def solid (_ : Unit) : Res Solid :=
  .ok (Solid.cylinder (vec (-13) 0 0) (vec 13 0 0) 2 ∪ Solid.cylinder (vec 0 (-13) 7.499995) (vec 0 13 7.499995) 5.5)

def volume (_ : Unit) : Val := π * (2 ^ 2 + 5.5 ^ 2) * 26 - (crossedBars 2 5.5 7.499995 1).1

def area (_ : Unit) : Val :=
  let (_, a, b) := crossedBars 2 5.5 7.499995 1
  2 * π * (2 + 5.5) * 26 + 2 * π * (2 ^ 2 + 5.5 ^ 2) - a - b

end BrepBench.tangent.crossed_cylinders_a_hair_deep_united
