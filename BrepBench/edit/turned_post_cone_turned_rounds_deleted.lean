import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.turned_post_cone_turned_rounds_deleted

/-- A turned post's shoulder fillet deleted, its cone rotated a radian about the axis, so that the cylinder and the
cone meet again. -/
def solid (_ : Unit) : Res Solid := do (← turnedPost 1).edited (without tori)

def volume (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := 6
  let H : Surd := 4
  let r : Surd := 2
  π * R ^ 2 * h + π * H * (R ^ 2 + R * r + r ^ 2) / 3

def area (_ : Unit) : Val :=
  let R : Surd := 5
  let h : Surd := 6
  let r : Surd := 2
  let H : Surd := 4
  π * R ^ 2 + 2 * π * (R * h) + π * (R + r) * √((R - r) ^ 2 + H ^ 2) + π * r ^ 2

end BrepBench.edit.turned_post_cone_turned_rounds_deleted
