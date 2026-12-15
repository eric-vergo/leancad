import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.sweep.circle_along_a_nearly_full_arc

/-- A circle swept along 350° of an arc. -/
def solid (_ : Unit) : Res Solid :=
  let (c, s) := degrees 350
  .ok (ring o zAxis 10 2 \ (halfSpace (vec 0 1 0) 0 ∩ halfSpace (vec s (-c) 0) 0))

def volume (_ : Unit) : Val :=
  let r : Surd := 2
  let R : Surd := 10
  π * r ^ 2 * R * (2 * π - acos (cosd 350))

def area (_ : Unit) : Val :=
  let r : Surd := 2
  let R : Surd := 10
  2 * π * r * R * (2 * π - acos (cosd 350)) + 2 * π * r ^ 2

end BrepBench.sweep.circle_along_a_nearly_full_arc
