import LeanKernel

/-!
# Cam

A plate cam: a base circle of 25 mm radius and a nose of 10 mm, joined by straight flanks, with a keyed bore.
-/

open LeanKernel Solid

namespace Examples.Parts.Cam

/-- The part. -/
def part : Res Solid := do
  -- The flanks touch both circles. The nose is centred 30 above the base circle's centre, so the
  -- flanks' normals have the sine 1/2.
  let c := root 3 / 2
  let outline := extrudePath (25 * c, 12.5) [.to (10 * c, 35), .arc (0, 30) true (-10 * c, 35),
      .to (-25 * c, 12.5), .arc (0, 0) true (25 * c, 12.5)] 0 12
  return cuts outline [cylinder (vec 0 0 (-1)) (vec 0 0 13) 8, block (vec (-2.5) 0 (-1)) (vec 2.5 10.3 13)]

/-- With both rims chamfered by 1 mm. -/
def chamfered : Res Solid := do
  let rim := fun (p : P3) => (p.z == 0 || p.z == 12) && Surd.lt 150 (p.x * p.x + p.y * p.y)
  (← part).bevelled rim (fun _ => true) (.two 1 1)

end Examples.Parts.Cam
