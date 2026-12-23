import LeanKernel

/-!
# Hopper

A hopper of 200 by 150 mm that narrows to 60 by 40, of 2 mm sheet, open at both ends.
-/

open LeanKernel Solid

namespace Examples.Parts.Hopper

/-- The solid hopper. -/
def body : Res Solid :=
  let at_ := fun (x y z : Surd) => [vec (-x) (-y) z, vec x (-y) z, vec x y z, vec (-x) y z]
  loft (at_ 30 20 0) (at_ 100 75 120)

/-- The part. -/
def part : Res Solid := do
  (← body).hollowed 2 fun s => facing (vec 0 0 1) 120 s || facing (vec 0 0 (-1)) 0 s

/-- With a flange around its top. -/
def flanged : Res Solid := do
  let rim := block (vec (-115) (-90) 118) (vec 115 90 120) \ block (vec (-98) (-73) 117) (vec 98 73 121)
  return (← part) ∪ rim

end Examples.Parts.Hopper
