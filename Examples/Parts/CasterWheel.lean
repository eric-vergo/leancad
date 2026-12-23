import LeanKernel

/-!
# CasterWheel

A caster wheel of 75 mm with a round tread, a hub, a web and four holes in the web.
-/

open LeanKernel Solid

namespace Examples.Parts.CasterWheel

/-- The part. -/
def part : Res Solid := do
  let tread ← revolvePath (28, -13) [.to (34, -13), .arc (34, -9.5) true (37.5, -9.5), .to (37.5, 9.5),
      .arc (34, 9.5) true (34, 13), .to (28, 13), .to (28, -13)]
  let web := cylinder (vec 0 0 (-4)) (vec 0 0 4) 29
  let hole := fun ((x, y) : P2) => cylinder (vec x y (-5)) (vec x y 5) 4
  return cuts (unions [tread, web, cylinder (vec 0 0 (-16)) (vec 0 0 16) 12])
    (cylinder (vec 0 0 (-17)) (vec 0 0 17) 6 ::
    [(20, 0), (0, 20), (-20, 0), (0, -20)].map hole)

/-- With rounds of 2 mm where the web meets the hub and the tread. -/
def rounded : Res Solid := do
  (← part).filleted (fun p => p.z * p.z == 16 && (p.x * p.x + p.y * p.y == 144 || p.x * p.x + p.y * p.y == 784)) 2

end Examples.Parts.CasterWheel
