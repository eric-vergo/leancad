import LeanKernel

/-!
# BearingBlock

A pillow block: a foot with two slots, and a housing for a bearing of 47 mm.
-/

open LeanKernel Solid

namespace Examples.Parts.BearingBlock

/-- The block, bored for a bearing of radius `r`. -/
def housing (r : Surd) : Solid :=
  let foot := block (vec (-65) (-20) 0) (vec 65 20 14)
  let body := block (vec (-33) (-20) 0) (vec 33 20 45) ∪ cylinder (vec 0 (-20) 45) (vec 0 20 45) 33
  let slot := fun (x : Surd) => block (vec (x - 5) (-5.5) (-1)) (vec (x + 5) 5.5 15) ∪
    cylinder (vec (x - 5) 0 (-1)) (vec (x - 5) 0 15) 5.5 ∪ cylinder (vec (x + 5) 0 (-1)) (vec (x + 5) 0 15) 5.5
  cuts (foot ∪ body) [cylinder (vec 0 (-15) 45) (vec 0 21 45) r, cylinder (vec 0 (-21) 45) (vec 0 (-14) 45) 15,
      slot 50, slot (-50)]

/-- The part. -/
def part : Res Solid := .ok (housing 23.5)

/-- With an oil hole from the top. -/
def oiled : Res Solid := do return (← part) \ cylinder (vec 0 0 60) (vec 0 0 80) 3

/-- With rounds of 5 mm where the body stands on the foot. -/
def rounded : Res Solid := do
  (← part).filleted (fun p => p.z == 14 && p.x * p.x == 33 * 33) 5

end Examples.Parts.BearingBlock
