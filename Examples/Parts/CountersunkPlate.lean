import LeanKernel

/-!
# CountersunkPlate

A strip of 120 by 25 by 4 mm with three countersunk holes and round ends.
-/

open LeanKernel Solid

namespace Examples.Parts.CountersunkPlate

/-- The part. -/
def part : Res Solid :=
  let strip := block (vec 12.5 0 0) (vec 107.5 25 4) ∪ cylinder (vec 12.5 12.5 0) (vec 12.5 12.5 4) 12.5
      ∪ cylinder (vec 107.5 12.5 0) (vec 107.5 12.5 4) 12.5
  let hole := fun (x : Surd) => cylinder (vec x 12.5 (-1)) (vec x 12.5 5) 2.25
      ∪ frustum (vec x 12.5 1.65) (vec x 12.5 4.65) 2.25 5.25
  .ok (cuts strip ([12.5, 60, 107.5].map hole))

/-- With the edge around its top rounded by 1 mm. -/
def rounded : Res Solid := do
  (← part).filleted (fun p => p.z == 4 && (p.y == 0 || p.y == 25 || p.x == 0 || p.x == 120)) 1

end Examples.Parts.CountersunkPlate
