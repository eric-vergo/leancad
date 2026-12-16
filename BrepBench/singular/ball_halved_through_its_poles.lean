import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.ball_halved_through_its_poles

/-- A sphere halved through its poles. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 ∩ halfSpace (vec (-1) 0 0) 0)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  2 * π * R ^ 3 / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  2 * π * R ^ 2 + π * R ^ 2

end BrepBench.singular.ball_halved_through_its_poles
