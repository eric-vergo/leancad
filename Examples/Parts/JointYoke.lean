import LeanKernel

/-!
# JointYoke

A yoke of a universal joint: a round bar with a gap, its ears rounded, and a cross hole.
-/

open LeanKernel Solid

namespace Examples.Parts.JointYoke

/-- The part. -/
def part : Res Solid :=
  let bar := cylinder (vec 0 0 0) (vec 0 0 45) 16
  let ears := cylinder (vec (-20) 0 45) (vec 20 0 45) 14 ∪ block (vec (-20) (-20) 0) (vec 20 20 40)
  .ok (cuts ((bar ∪ cylinder (vec 0 0 45) (vec 0 0 60) 16) ∩ ears) [block (vec (-9) (-20) 22) (vec 9 20 62),
      cylinder (vec (-20) 0 45) (vec 20 0 45) 5, cylinder (vec 0 0 (-1)) (vec 0 0 23) 7])

end Examples.Parts.JointYoke
