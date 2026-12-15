import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.tangent.half_balls_overlapping

/-- Two half balls of one ball, overlapping. -/
def solid (_ : Unit) : Res Solid := .ok ((ball o 5 ∩ halfSpace (vec 0 0 (-1)) 0) ∪ (ball o 5 ∩ halfSpace (vec (-1) 0 0) 0))

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  3 / 4 * 4 * π * R ^ 3 / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  4 * π * R ^ 2

end BrepBench.tangent.half_balls_overlapping
