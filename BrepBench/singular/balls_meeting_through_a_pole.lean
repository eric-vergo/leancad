import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.singular.balls_meeting_through_a_pole

/-- Two spheres meeting through a pole of each. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 5 ∪ ball (vec 4.8 0 3.6) 5)

def volume (_ : Unit) : Val :=
  let r : Surd := 5
  let d : Surd := 6
  let h : Surd := r - d / 2
  2 * 4 * π * r ^ 3 / 3 - 2 * π * h ^ 2 * (3 * r - h) / 3

def area (_ : Unit) : Val :=
  let r : Surd := 5
  let d : Surd := 6
  2 * 4 * π * r ^ 2 - 2 * 2 * π * r * (r - d / 2)

end BrepBench.singular.balls_meeting_through_a_pole
