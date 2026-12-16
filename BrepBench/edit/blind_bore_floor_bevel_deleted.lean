import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.blind_bore_floor_bevel_deleted

/-- A blind bore's floor chamfer deleted, so that the floor and the wall meet again. -/
def solid (_ : Unit) : Res Solid :=
  (cuts (block (vec (-10) (-10) 0) (vec 10 10 10)) [drill 0 0 4 5 11, frustum (vec 0 0 5) (vec 0 0 4) 4 3]).edited (without cones)

def volume (_ : Unit) : Val := 20 * 20 * 10 - π * 4 ^ 2 * 6

def area (_ : Unit) : Val := 2 * (20 * 20 + 20 * 10 + 20 * 10) - π * 4 ^ 2 + 2 * π * 4 * 6 + π * 4 ^ 2

end BrepBench.edit.blind_bore_floor_bevel_deleted
