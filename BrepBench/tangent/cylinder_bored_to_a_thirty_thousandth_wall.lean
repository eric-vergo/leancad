import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.cylinder_bored_to_a_thirty_thousandth_wall

/-- A cylinder of radius 5 bored through to a wall three hundred-thousandths thick. -/
def solid (_ : Unit) : Res Solid := .ok (drill 0 0 5 0 10 \ drill 0 0 4.99997 0 10)

def volume (_ : Unit) : Val :=
  let h : Surd := 10
  let R : Surd := 5
  let r : Surd := 499997 / 100000
  π * h * (R ^ 2 - r ^ 2)

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let r : Surd := 499997 / 100000
  let h : Surd := 10
  2 * π * (R ^ 2 - r ^ 2) + 2 * π * h * (R + r)

end BrepBench.tangent.cylinder_bored_to_a_thirty_thousandth_wall
