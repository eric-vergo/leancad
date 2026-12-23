import LeanKernel

/-!
# Smooth lofts

    lake exe lofts DIR

Lofts through two and more outlines, each with bounds on its volume and a picture in the folder `DIR`. In the pictures
the dark lines are the outlines and the lines along which their matched corners go. After some that stand alone come every
kind of loft through one square, one circle and one hexagon, the ways to match two squares, lofts with solids, and hollow ones.

## Tags

loft, picture, volume
-/

open LeanKernel LeanKernel.Loft

namespace Examples

/-- A square, a circle and a hexagon, one above the other. -/
def three : List Outline := [.square 40 0, .circle 15 40, .regular 6 25 80]

/-- A square, and a smaller one that is turned by 45 degrees. -/
def two : List Outline := [.square 40 0, (Outline.square 30 50).turned 45]

/-- The lofts, each with a name. -/
def lofts : List (String × Res Loft) := [
  ("square-to-round", Loft.through [.square 40 0, .circle 15 60]),
  ("vase", Loft.through [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80]),
  ("duct", Loft.through [.rect 60 40 0, (Outline.circle 15 50).moved 40 0, (Outline.circle 15 80).moved 60 0] (below := .square) (above := .square)),
  ("triangle-quarter-turn", Loft.through [.regular 3 20 0, (Outline.regular 3 20 40).turned 90] (matching := .inOrder)),
  ("half-turn", Loft.through [.square 40 0, (Outline.square 40 50).turned 180] (matching := .inOrder)),
  ("point-pyramid", Loft.through [.square 40 0, .point 0 0 60]),
  ("point-bud", Loft.through [.circle 10 0, .circle 25 25, .point 0 0 70] (below := .square)),
  ("point-spindle", Loft.through [.point 0 0 0, .circle 20 30, .square 20 60, .point 0 0 90]),
  -- Tilted outlines.
  ("tilted-elbow", Loft.through [.circle 15 0, ((Outline.circle 15 60).tilted 45 (axis := 90)).moved 20 0] (below := .square) (above := .square)),
  ("tilted-square-to-round", Loft.through [.square 40 0, ((Outline.circle 15 60).tilted 30 (axis := 90)).moved 10 0] (above := .square)),
  ("tilted-both", Loft.through [(Outline.square 40 0).tilted 20, .circle 15 40, (Outline.circle 12 80).tilted (-30) (axis := 45)]),
  -- The skin.
  ("kind-straight", Loft.through three (skin := .straight)),
  ("kind-smooth", Loft.through three),
  -- Each end by itself.
  ("kind-below-square", Loft.through three (below := .square)),
  ("kind-above-square", Loft.through three (above := .square)),
  ("kind-both-square", Loft.through three (below := .square) (above := .square)),
  ("kind-both-square-held", Loft.through three (below := .square (hold := 12)) (above := .square (hold := 12))),
  ("kind-below-leaning-out", Loft.through three (below := .leaning 20)),
  ("kind-below-leaning-in", Loft.through three (below := .leaning (-30))),
  ("kind-above-leaning-out-held", Loft.through three (above := .leaning 20 (hold := 8))),
  ("kind-below-free-above-square-held", Loft.through three (above := .square (hold := 20))),
  -- The matching.
  ("kind-by-direction", Loft.through three (matching := .byDirection)),
  ("kind-by-hand", Loft.through three
    (matching := .byHand [[0, 1, 3/2, 2, 3, 7/2], [5/8, 7/8, 0, 1/8, 3/8, 1/2], [5, 0, 1, 2, 3, 4]])),
  ("kind-in-order", Loft.through three (matching := .inOrder)),
  ("kind-starting", Loft.through three (matching := .starting [0, 0, 1])),
  ("kind-straight-with-an-end", Loft.through three (skin := .straight) (below := .square)),
  ("match-least-twist", Loft.through two),
  ("match-by-direction", Loft.through two (matching := .byDirection)),
  ("match-in-order", Loft.through two (matching := .inOrder)),
  ("match-starting", Loft.through two (matching := .starting [0, 3])),
  ("match-by-hand", Loft.through two (matching := .byHand [[0, 1/2, 1, 2, 3], [0, 1/4, 1, 2, 3]]))]

/-- An adapter from a square to a circle. -/
def adapter : Loft.Built := (Loft.through [.square 40 0, .circle 15 60]).built
/-- A square plate with a hole at each corner. -/
def plate : Solid :=
  let bolt := fun (x y : Surd) => Solid.cylinder (vec x y (-20)) (vec x y 20) 4
  (((Solid.block (vec (-45) (-45) (-6)) (vec 45 45 0) \ bolt 35 35) \ bolt (-35) 35) \ bolt 35 (-35)) \ bolt (-35) (-35)

/-- Lofts joined to solids and cut by them. -/
def built : List (String × Loft.Built) := [
  ("built-flange", adapter ∪ Solid.cylinder (vec 0 0 (-5)) (vec 0 0 0) 40),
  ("built-flat-cut", adapter \ Solid.block (vec (-100) (-100) 40) (vec 100 100 100)),
  ("built-drill-across", adapter \ Solid.cylinder (vec (-60) 0 30) (vec 60 0 30) 6),
  ("built-drill-down", adapter \ Solid.cylinder (vec 0 0 (-1)) (vec 0 0 61) 5),
  ("built-notch", adapter \ Solid.block (vec 10 (-50) 20) (vec 50 50 40)),
  ("built-duct", (adapter ∪ plate ∪ Solid.cylinder (vec 0 0 60) (vec 0 0 66) 25) \
    Loft.through [.square 34 (-10), .square 34 0, .circle 12 60, .circle 12 70] (skin := .straight)),
  ("hollow-duct", hollow [.square 40 0, .circle 15 60] [[.square 34 0, .circle 12 60]]),
  ("built-drill-wide", Loft.through [.square 40 0, .circle 15 60] \ Solid.cylinder (vec 0 0 30) (vec 0 0 61) 15),
  ("hollow-elbow", hollow [.circle 15 0, ((Outline.circle 15 60).tilted 45 (axis := 90)).moved 20 0]
    [[.circle 12 0, ((Outline.circle 12 60).tilted 45 (axis := 90)).moved 20 0]] (below := .square) (above := .square)),
  ("hollow-vase", hollow [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80] [[.circle 18 3, .circle 28 25, .circle 10 60, .circle 16 80]]),
  ("hollow-two-holes", hollow [.square 60 0, .square 40 60] [
    [(Outline.circle 8 0).moved 13 0, (Outline.circle 5 60).moved 9 0], [(Outline.square 14 0).moved (-13) 0, (Outline.circle 5 60).moved (-9) 0]]),
  ("hollow-vase-cut", hollow [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80] [[.circle 18 3, .circle 28 25, .circle 10 60, .circle 16 80]] \
    Solid.block (vec (-100) 0 (-1)) (vec 100 100 81))]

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
  for (name, b) in Examples.built do
    match b.mesh with
    | .error why => IO.println s!"{name}: refused: {why}"
    | .ok m =>
      IO.println s!"{name}: {b.told}, {m.triangles.size} triangles"
      if let .ok png := m.picture (vec (-2) (-3) (-2)) 480 then IO.FS.writeBinFile (dir / s!"{name}.png") png
  return 0
