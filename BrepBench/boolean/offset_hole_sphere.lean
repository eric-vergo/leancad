import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.boolean.offset_hole_sphere

/-- A sphere of radius 20 with a hole of radius 6 bored through it, 5 off its centre. -/
def solid (_ : Unit) : Res Solid := .ok (ball o 20 \ Solid.cylinder (vec 5 (-21) 0) (vec 5 21 0) 6)

def volume (_ : Unit) : Val :=
  -- The volume is a third of `∮ x · n` about the centre. On the hole's wall the integrand is `-(6 + 5 cos θ)`.
  let of := fun w => (Val.swing w 0 (-60) 339 (-1) 1).toOption.getD 0
  (20 * ballPastBore 20 6 5 - 4 * 6 * (6 * of .one + 5 * of .cos)) / 3

def area (_ : Unit) : Val :=
  let of := fun w => (Val.swing w 0 (-60) 339 (-1) 1).toOption.getD 0
  ballPastBore 20 6 5 + 4 * 6 * of .one

end BrepBench.boolean.offset_hole_sphere
