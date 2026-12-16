import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.ball_flat_deleted

/-- A truncated sphere's flat face deleted, so that the sphere is whole again. -/
def solid (_ : Unit) : Res Solid := (ball o 5 ∩ halfSpace zAxis 3).edited (without planes)

def volume (_ : Unit) : Val := 4 / 3 * π * 5 ^ 3

def area (_ : Unit) : Val := 4 * π * 5 ^ 2

end BrepBench.edit.ball_flat_deleted
