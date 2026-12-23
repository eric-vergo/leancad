import LeanKernel

/-!
# DrivePin

A dowel pin of 10 by 40 mm with a round end, a chamfered end and a cross hole.
-/

open LeanKernel Solid

namespace Examples.Parts.DrivePin

/-- The part. -/
def part : Res Solid := do
  let bar ← revolvePath (0, 0) [.to (4, 0), .to (5, 1), .to (5, 37), .arc (2, 37) true (2, 40), .to (0, 40)]
  return bar \ cylinder (vec (-6) 0 31) (vec 6 0 31) 1.5

/-- With both mouths of the cross hole chamfered by 0.5 mm. -/
def holeChamfered : Res Solid := do
  (← part).bevelled (fun p => (p.z - 31) * (p.z - 31) + p.y * p.y == 2.25) (fun s =>
      s.kind = "cylinder") (.two 0.5 0.5)

end Examples.Parts.DrivePin
