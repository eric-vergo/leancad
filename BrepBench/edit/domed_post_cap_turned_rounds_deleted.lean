import BrepBench.util
open LeanKernel Solid BrepBench

namespace BrepBench.edit.domed_post_cap_turned_rounds_deleted

/-- A post capped by a sphere, the cap rotated 1.5 radians about the axis, its rim fillet deleted, so that the
cylinder and the sphere meet again. -/
def solid (_ : Unit) : Res Solid := do (← domedPost).edited (without tori)

def volume (_ : Unit) : Val :=
  let r : Surd := 4
  let h : Surd := 6
  let c : Surd := 2
  let R : Surd := 5
  π * r ^ 2 * h + π * c ^ 2 * (3 * R - c) / 3

def area (_ : Unit) : Val :=
  let r : Surd := 4
  let h : Surd := 6
  let R : Surd := 5
  let c : Surd := 2
  π * r ^ 2 + 2 * π * (r * h) + 2 * π * (R * c)

end BrepBench.edit.domed_post_cap_turned_rounds_deleted
