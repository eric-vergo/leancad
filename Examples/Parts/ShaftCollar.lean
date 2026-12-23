import LeanKernel

/-!
# ShaftCollar

A split shaft collar of 40 mm for a shaft of 20 mm, with a clamping screw.
-/

open LeanKernel Solid

namespace Examples.Parts.ShaftCollar

/-- The part. -/
def part : Res Solid :=
  .ok (cuts (cylinder (vec 0 0 0) (vec 0 0 12) 20) [cylinder (vec 0 0 (-1)) (vec 0 0 13) 10,
      block (vec 0 (-1) (-1)) (vec 21 1 13),
    cylinder (vec 15 (-21) 6) (vec 15 21 6) 2.1, cylinder (vec 15 6 6) (vec 15 21 6) 4])

/-- With both outer rims chamfered by 1 mm before it is split. -/
def chamfered : Res Solid := do
  let turned ← (cylinder (vec 0 0 0) (vec 0 0 12) 20).bevelled (fun _ => true) (fun _ => true) (.two 1 1)
  return cuts turned [cylinder (vec 0 0 (-1)) (vec 0 0 13) 10, block (vec 0 (-1) (-1)) (vec 21 1 13),
    cylinder (vec 15 (-21) 6) (vec 15 21 6) 2.1, cylinder (vec 15 6 6) (vec 15 21 6) 4]

end Examples.Parts.ShaftCollar
