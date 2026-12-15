import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.sweep.square_along_a_nearly_full_arc

/-- A square swept along 350° of an arc. -/
def solid (_ : Unit) : Res Solid :=
  let (c, s) := degrees 350
  .ok (revolve [(9, -1), (11, -1), (11, 1), (9, 1)] \ (halfSpace (vec 0 1 0) 0 ∩ halfSpace (vec s (-c) 0) 0))

def volume (_ : Unit) : Val :=
  let a : Surd := 2
  let R : Surd := 10
  a ^ 2 * R * (2 * π - acos (cosd 350))

def area (_ : Unit) : Val := 80 * (2 * π - acos (cosd 350)) + 8

end BrepBench.sweep.square_along_a_nearly_full_arc
