import LeanKernel

/-!
# HexNut

A hex nut of 19 mm across its flats for M12, without its thread, chamfered on both sides.
-/

open LeanKernel Solid

namespace Examples.Parts.HexNut

/-- The prism of the nut, bored. -/
def blank : Solid :=
  let d := 19 / root 3
  extrude [(d, 0), (d / 2, 9.5), (-d / 2, 9.5), (-d, 0), (-d / 2, -9.5), (d / 2, -9.5)] 0 10.8
      \ cylinder (vec 0 0 (-1)) (vec 0 0 12) 5.1

/-- The corners are turned off by a cone of 30° that touches the flats' circle on each face. -/
def part : Res Solid :=
  let t := 1 / root 3
  .ok (blank ∩ revolve [(0, 0), (9.5, 0), (12.5, 3 * t), (12.5, 10.8 - 3 * t), (9.5, 10.8), (0, 10.8)])

/-- With the bore chamfered by 1 mm on both sides. -/
def boreChamfered : Res Solid := do
  (← part).bevelled (fun p => p.x * p.x + p.y * p.y == 5.1 * 5.1) (fun _ => true) (.two 1 1)

end Examples.Parts.HexNut
