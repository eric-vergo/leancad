import LeanKernel

/-!
# Reducer

A concentric pipe reducer from 88.9 to 60.3 mm with straight ends.
-/

open LeanKernel Solid

namespace Examples.Parts.Reducer

/-- The part. -/
def part : Res Solid :=
  .ok (revolve [(40.9, 0), (44.45, 0), (44.45, 15), (30.15, 75), (30.15, 90), (26.25, 90), (26.25, 75), (40.9, 15)])

/-- With rounds of 20 mm where the cone meets the ends, outside. -/
def rounded : Res Solid := do
  (← part).filleted (fun p =>
    let d := p.x * p.x + p.y * p.y
    d == 44.45 * 44.45 && p.z == 15 || d == 30.15 * 30.15 && p.z == 75) 20

end Examples.Parts.Reducer
