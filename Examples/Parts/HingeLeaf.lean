import LeanKernel

/-!
# HingeLeaf

A hinge leaf of 60 by 35 mm with two knuckles for a pin.
-/

open LeanKernel Solid

namespace Examples.Parts.HingeLeaf

/-- The part. -/
def part : Res Solid :=
  let knuckle := fun (a b : Surd) => cylinder (vec a 0 5) (vec b 0 5) 5 ∪ block (vec a 0 0) (vec b 6 3)
  let holes := [10, 50].map fun (x : Surd) => cylinder (vec x 25 (-1)) (vec x 25 4) 2.25
      ∪ frustum (vec x 25 1) (vec x 25 4) 2.25 5.25
  .ok (cuts (unions [block (vec 0 6 0) (vec 60 35 3), knuckle 0 12, knuckle 24 36,
      knuckle 48 60]) (cylinder (vec (-1) 0 5) (vec 61 0 5) 2.5 :: holes))

/-- With the two far corners rounded by 6 mm. -/
def rounded : Res Solid := do
  (← part).filleted (fun p => p.y == 35 && (p.x == 0 || p.x == 60) && p.z != 0 && p.z != 3) 6

end Examples.Parts.HingeLeaf
