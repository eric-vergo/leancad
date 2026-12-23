import LeanKernel

/-!
# SnapRing

A retaining ring for a shaft of 30 mm, with an eccentric outside, two ears and holes in them.
-/

open LeanKernel Solid

namespace Examples.Parts.SnapRing

/-- The part. -/
def part : Res Solid :=
  let ring := cylinder (vec 0 1 0) (vec 0 1 1.5) 17.5 ∪ cylinder (vec 3.5 (-16) 0) (vec 3.5 (-16) 1.5) 3
      ∪ cylinder (vec (-3.5) (-16) 0) (vec (-3.5) (-16) 1.5) 3
  .ok (cuts ring [cylinder (vec 0 0 (-1)) (vec 0 0 2) 14, block (vec (-2) (-25) (-1)) (vec 2 (-10) 2),
    cylinder (vec 3.8 (-16.5) (-1)) (vec 3.8 (-16.5) 2) 1, cylinder (vec (-3.8) (-16.5) (-1)) (vec (-3.8) (-16.5) 2) 1])

end Examples.Parts.SnapRing
