import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.cone_hollowed_to_a_thousandth_wall

/-- A cone of base radius 5 hollowed to a wall a thousandth thick at its base. -/
def solid (_ : Unit) : Res Solid := .ok (frustum o (vec 0 0 10) 5 0 \ frustum o (vec 0 0 10) 4.999 0)

def volume (_ : Unit) : Val :=
  let h : Surd := 10
  let R : Surd := 5
  let r : Surd := 4999 / 1000
  π * h * (R ^ 2 - r ^ 2) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let r : Surd := 4999 / 1000
  let h : Surd := 10
  π * (R ^ 2 - r ^ 2) + π * r * √(r ^ 2 + h ^ 2) + π * R * √(R ^ 2 + h ^ 2)

end BrepBench.tangent.cone_hollowed_to_a_thousandth_wall
