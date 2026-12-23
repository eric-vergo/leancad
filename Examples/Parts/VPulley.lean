import LeanKernel

/-!
# VPulley

A V-belt pulley of 100 mm with one groove of 38°, a bore of 20 mm with a keyway, and six holes in its web.
-/

open LeanKernel Solid

namespace Examples.Parts.VPulley

/-- The pulley with a rim `t` thick under the groove. -/
def pulley (t : Surd) : Solid :=
  let k := tanDeg 19
  let body := unions [cylinder (vec 0 0 (-10)) (vec 0 0 10) 50
      \ (cylinder (vec 0 0 4) (vec 0 0 11) (39 - t) ∪ cylinder (vec 0 0 (-11)) (vec 0 0 (-4)) (39 - t)),
      cylinder (vec 0 0 (-16)) (vec 0 0 16) 17]
  let groove := revolve [(39, -6.5 + 11 * k), (51, -6.5 - k), (51, 6.5 + k), (39, 6.5 - 11 * k)]
  let hole := fun (i : Nat) =>
    let (c, s) := degrees (60 * i)
    cylinder (vec (25.5 * c) (25.5 * s) (-5)) (vec (25.5 * c) (25.5 * s) 5) 4.5
  cuts body ([groove, cylinder (vec 0 0 (-17)) (vec 0 0 17) 10,
      block (vec (-3) 0 (-17)) (vec 3 12.8 17)] ++ (List.range 6).map hole)

/-- The part. -/
def part : Res Solid := .ok (pulley 5)

/-- The part with a rim of 3 mm under the groove. -/
def thinnerRim : Res Solid := .ok (pulley 3)

/-- With the outer rims rounded by 1 mm. -/
def rounded : Res Solid := do
  (← part).filleted (fun p => p.z * p.z == 100 && p.x * p.x + p.y * p.y == 2500) 1

end Examples.Parts.VPulley
