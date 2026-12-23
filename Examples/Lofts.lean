import LeanKernel

/-!
# Smooth lofts

    lake exe lofts DIR

Lofts through two and more outlines, each with bounds on its volume and a picture in the folder `DIR`. In the pictures
the dark lines are the outlines and the lines along which their matched corners go.

## Tags

loft, picture, volume
-/

open LeanKernel

namespace Examples

/-- The lofts, each with a name. -/
def lofts : List (String × Res Loft) := [
  ("square-to-round", Loft.straight [.square 40 0, .circle 15 60]),
  ("vase", Loft.through [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80]),
  ("square-circle-hexagon-free", Loft.through [.square 40 0, .circle 15 40, .regular 6 25 80]),
  ("square-circle-hexagon-square-ends", Loft.through [.square 40 0, .circle 15 40, .regular 6 25 80] .square .square),
  ("square-circle-hexagon-straight", Loft.straight [.square 40 0, .circle 15 40, .regular 6 25 80]),
  ("triangle-quarter-turn", Loft.straight [.regular 3 20 0, (Loft.Outline.regular 3 20 40).turned 90] .inOrder),
  ("duct", Loft.through [.rect 60 40 0, (Loft.Outline.circle 15 50).moved 40 0, (Loft.Outline.circle 15 80).moved 60 0] .square .square),
  ("square-45-least-twist", Loft.through [.square 40 0, (Loft.Outline.square 30 50).turned 45]),
  ("square-45-by-direction", Loft.through [.square 40 0, (Loft.Outline.square 30 50).turned 45] (matching := .direction)),
  ("half-turn", Loft.straight [.square 40 0, (Loft.Outline.square 40 50).turned 180] .inOrder)]

end Examples

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "."
  IO.FS.createDirAll dir
  for (name, t) in Examples.lofts do
    match t with
    | .error why => IO.println s!"{name}: refused: {why}"
    | .ok t =>
      IO.println s!"{name}: {t.told}"
      if let .ok png := t.picture (vec (-2) (-3) (-2)) 480 then IO.FS.writeBinFile (dir / s!"{name}.png") png
  return 0
