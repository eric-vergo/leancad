import LeanKernel

/-!
# DovetailSlide

A slide of 80 mm with a dovetail groove of 60°, and tapped holes in it.
-/

open LeanKernel Solid

namespace Examples.Parts.DovetailSlide

/-- The part. -/
def part : Res Solid := do
  let k := root 3
  let outline := [(-30, 0), (-12, 0), (-12 - 10 / k, 10), (12 + 10 / k, 10), (12, 0), (30, 0), (30, 25), (-30, 25)]
  let body ← (extrude outline (-80) 0).upright
  return cuts body [cylinder (vec (-20) 20 13) (vec (-20) 20 26) 2.5, cylinder (vec 20 20 13) (vec 20 20 26) 2.5,
    cylinder (vec (-20) 60 13) (vec (-20) 60 26) 2.5, cylinder (vec 20 60 13) (vec 20 60 26) 2.5]

/-- With the sharp inner corners of the groove relieved by round grooves of 1 mm. -/
def relieved : Res Solid := do
  let x := 12 + 10 / root 3
  return cuts (← part) [cylinder (vec x (-1) 10) (vec x 81 10) 1, cylinder (vec (-x) (-1) 10) (vec (-x) 81 10) 1]

/-- With the four long outer edges chamfered by 2 mm. -/
def chamfered : Res Solid := do
  (← part).bevelled (fun p => p.x * p.x == 900 && (p.z == 0 || p.z == 25)) (fun _ => true) (.two 2 2)

end Examples.Parts.DovetailSlide
