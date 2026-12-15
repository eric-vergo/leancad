import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.bore_a_micron_from_the_wall

/-- A tube bored off center, its wall a micron thin on one side. -/
def solid (_ : Unit) : Res Solid := .ok (drill 0 0 5 0 10 \ drill 0.999999 0 4 (-1) 11)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let r : Surd := 4
  let H : Surd := 10
  π * (R ^ 2 - r ^ 2) * H

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let r : Surd := 4
  let H : Surd := 10
  2 * π * (R + r) * H + 2 * π * (R ^ 2 - r ^ 2)

end BrepBench.tangent.bore_a_micron_from_the_wall
