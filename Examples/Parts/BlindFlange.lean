import LeanKernel

/-!
# BlindFlange

A blind flange: a disc of 200 mm with eight bolt holes and a sealing groove.
-/

open LeanKernel Solid

namespace Examples.Parts.BlindFlange

/-- The part. -/
def part : Res Solid :=
  let hole := fun (i : Nat) =>
    let (c, s) := degrees (45 * i + 22.5)
    cylinder (vec (80 * c) (80 * s) (-1)) (vec (80 * c) (80 * s) 23) 9
  .ok (cuts (cylinder (vec 0 0 0) (vec 0 0 22) 100) (revolve [(55, 19), (59, 19), (59, 23),
      (55, 23)] :: (List.range 8).map hole))

/-- With both rims rounded by 2 mm. -/
def rounded : Res Solid := do
  (← part).filleted (fun p => p.x * p.x + p.y * p.y == 10000) 2

end Examples.Parts.BlindFlange
