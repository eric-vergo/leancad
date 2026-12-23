import LeanKernel

/-!
# PipeFlange

A pipe flange of 165 mm with a raised face, a hub and a circle of bolt holes.
-/

open LeanKernel Solid

namespace Examples.Parts.PipeFlange

/-- The flange with `n` bolt holes on a circle of 125 mm. -/
def flange (n : Nat) : Solid :=
  let body := cylinder (vec 0 0 0) (vec 0 0 18) 82.5 ∪ cylinder (vec 0 0 18) (vec 0 0 20) 51
      ∪ frustum (vec 0 0 0) (vec 0 0 (-32)) 45 34
  let hole := fun (i : Nat) =>
    let (c, s) := degrees (360 * i / n)
    cylinder (vec (62.5 * c) (62.5 * s) (-1)) (vec (62.5 * c) (62.5 * s) 19) 9
  cuts body (cylinder (vec 0 0 (-33)) (vec 0 0 21) 26 :: (List.range n).map hole)

/-- The part. -/
def part : Res Solid := .ok (flange 4)

/-- The part with eight bolt holes. -/
def eightHoles : Res Solid := .ok (flange 8)

/-- With a chamfer of 2 mm around the rim and in the bore. -/
def chamfered : Res Solid := do
  (← part).bevelled (fun p =>
    let d := p.x * p.x + p.y * p.y
    (d == 82.5 * 82.5) || (d == 26 * 26 && p.z == 20)) (fun _ => true) (.two 2 2)

/-- With a round of 5 mm between the hub and the disc. -/
def hubRounded : Res Solid := do
  (← part).filleted (fun p => p.z == 0 && p.x * p.x + p.y * p.y == 45 * 45) 5

end Examples.Parts.PipeFlange
