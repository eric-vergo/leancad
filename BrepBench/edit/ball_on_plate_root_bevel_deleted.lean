import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.ball_on_plate_root_bevel_deleted

/-- A sphere set into a plate, its root chamfer deleted, so that the plate and the sphere meet again. -/
def solid (_ : Unit) : Res Solid := (drill 0 0 8 (-2) 0 ∪ ball (vec 0 0 1) 3 ∪ frustum o zAxis 4 3).edited (without cones)

def volume (_ : Unit) : Val :=
  let h : Surd := 4
  let R : Surd := 3
  π * 8 ^ 2 * 2 + π * h ^ 2 * (3 * R - h) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 3
  let h : Surd := 4
  π * 8 ^ 2 + 2 * π * 8 * 2 + (π * 8 ^ 2 - π * 8) + 2 * π * (R * h)

end BrepBench.edit.ball_on_plate_root_bevel_deleted
