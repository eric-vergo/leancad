import LeanKernel.LoftShown
import LeanKernel.LoftCells

/-!
# Tests of lofts joined to solids, cut by them and intersected with them

In this file the triangles of such a recipe (`Loft.Built.mesh`) are tested to close up, and to bound the volume that is
known from a closed form or was integrated outside the kernel over the cross-sections, and the bounds of
`Loft.Built.volumeWithin` to hold that volume and to be close together. Points are looked at by
`Loft.Built.place`, which is by exact signs and enclosures, and compared with the side that the triangles' surfaces are on. The meshes and the
files are in floating point.

## Tags

loft, boolean operation, test, mesh, STEP
-/

open LeanKernel LeanKernel.Loft

namespace LoftBuiltTests

def adapter := Loft.through [.square 40 0, .circle 15 60]
def tapered := Loft.through [.square 40 0, .square 20 60]
def three : List Outline := [.square 40 0, .circle 15 40, .regular 6 25 80]
def rod (p q : P3) (r : Surd) : Solid := .cylinder p q r

/-- A square plate with a hole at each corner. -/
def plate : Solid :=
  let bolt := fun (x y : Surd) => rod (vec x y (-20)) (vec x y 20) 4
  (((Solid.block (vec (-45) (-45) (-6)) (vec 45 45 0) \ bolt 35 35) \ bolt (-35) 35) \ bolt 35 (-35)) \ bolt (-35) (-35)

/-- The recipes, each with its volume. That of the adapter alone is 67744.7579. -/
def known : List (String × Built × Float) := [
  ("a flange below", adapter ∪ rod (vec 0 0 (-5)) (vec 0 0 0) 40, 92877.4991),
  ("a flange around the foot", adapter ∪ rod (vec 0 0 (-5)) (vec 0 0 5) 40, 110225.0579),
  ("a drill down the axis of a square taper", tapered \ rod (vec 0 0 (-10)) (vec 0 0 100) 5, 51287.6110),
  ("a drill down the axis", adapter \ rod (vec 0 0 (-10)) (vec 0 0 100) 5, 63032.3690),
  ("a drill across", adapter \ rod (vec (-60) 0 30) (vec 60 0 30) 6, 63805.1248),
  ("a drill across, beside the axis", adapter \ rod (vec (-60) 9 25) (vec 60 9 25) 5, 65027.4978),
  ("a flat cut", tapered \ Solid.block (vec (-100) (-100) 20) (vec 100 100 100), 26962.9630),
  ("a notch in the side", adapter \ Solid.block (vec 10 (-50) 20) (vec 50 50 40), 63435.7229),
  ("a post on a circle of the same radius", adapter ∪ rod (vec 0 0 60) (vec 0 0 80) 15, 81881.9248),
  ("a block on the same square", adapter ∪ Solid.block (vec (-20) (-20) (-10)) (vec 20 20 0), 83744.7579),
  ("a ball apart", adapter ∪ Solid.ball (vec 100 0 0) 10, 71933.5481),
  ("a hollow of a ball", adapter \ Solid.ball (vec 0 0 20) 8, 65600.0973),
  ("a ball that is not met", adapter \ Solid.ball (vec 100 0 0) 10, 67744.7579)]

/-- More recipes with their volumes, for the bounds alone. -/
def bounded : List (String × Built × Float) := [
  ("a blind hole", adapter \ rod (vec 0 0 40) (vec 0 0 100) 5, 66173.9616),
  ("a counterbore", (adapter \ rod (vec 0 0 (-10)) (vec 0 0 100) 5) \ rod (vec 0 0 50) (vec 0 0 100) 10, 60676.1745),
  ("a square hole", adapter \ Solid.block (vec (-4) (-4) (-1)) (vec 4 4 61), 63904.7579),
  ("a countersink", adapter \ Solid.frustum (vec 0 0 50) (vec 0 0 61) 2 11, 66403.9988),
  ("a drill and a flange", (adapter ∪ rod (vec 0 0 (-5)) (vec 0 0 0) 40) \ rod (vec 0 0 (-10)) (vec 0 0 100) 5, 87772.4110),
  ("a loft that lies, and a drill across it", Built.placed adapter (vec 0 0 0) (vec 0 1 0) (vec 0 0 1) (vec 1 0 0) \ rod (vec 30 (-60) 0) (vec 30 60 0) 6, 63805.1248)]

/-- Whether the bounds on the volume hold `v`, which is known to a thousandth, and are no further apart than a five-thousandth of it. -/
def holds (b : Built) (v : Float) : Bool := match b.volumeWithin with
  | .ok a => Rat.float a.lo ≤ v + 0.001 && v - 0.001 ≤ Rat.float a.hi && a.lo ≤ a.hi && (a.hi - a.lo) * 5000 ≤ a.lo
  | .error _ => false

/-- Recipes of which only the triangles are tested, not the volume. -/
def others : List (String × Built) := [
  ("a loft less a loft", adapter \ Loft.through [.square 34 (-1), .circle 12 61]),
  ("a loft less a loft that ends with it", adapter \ Loft.through [.square 34 0, .circle 12 60]),
  ("a duct with two flanges", (adapter ∪ plate ∪ rod (vec 0 0 60) (vec 0 0 66) 25) \
    Loft.through [.square 34 (-10), .square 34 0, .circle 12 60, .circle 12 70] (skin := .straight)),
  ("a drill through a crease", Loft.through three (skin := .straight) \ rod (vec (-60) 0 40) (vec 60 0 40) 6),
  ("a drill through a skin that is held", Loft.through three (below := .square (hold := 12)) (above := .square (hold := 12)) \ rod (vec (-60) 0 30) (vec 60 0 30) 6),
  ("a loft that lies, and a ball", Built.placed adapter (vec 0 0 0) (vec 0 1 0) (vec 0 0 1) (vec 1 0 0) ∪ Solid.ball (vec 0 0 0) 24),
  ("a ring about the rim", adapter ∪ Solid.ring (vec 0 0 60) (vec 0 0 1) 15 4),
  ("what a ball has in common with a loft", adapter ∩ Solid.ball (vec 0 0 20) 24),
  ("a half-space", adapter ∩ Solid.prim [(.plane (vec 1 1 1) 20, false)] none),
  ("a countersunk hole", (adapter \ Solid.frustum (vec 0 0 50) (vec 0 0 61) 2 11) \ rod (vec 0 0 (-1)) (vec 0 0 61) 4)]

def refusals : List (String × Built × String) := [
  ("a loft that is refused", Loft.through [.square 40 0] ∪ Solid.ball (vec 0 0 0) 1, "fewer than two outlines"),
  ("a solid that is refused", adapter ∪ Solid.ball (vec 0 0 0) 0, "no radius"),
  ("nothing left", adapter ∩ Solid.ball (vec 100 0 0) 10, "nothing is left"),
  ("an elliptic hole", adapter \ Solid.prim [(.tube (vec 0 0 0) (vec 3 0 0) (vec 0 5 0), false)] none, "elliptic cylinder"),
  ("without end", adapter ∪ Solid.prim [(.plane (vec 0 0 1) 0, false)] none, "without end"),
  ("a frame that is not right-handed", Built.placed adapter (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 (-1)), "right-handed"),
  ("a frame that is longer", Built.placed adapter (vec 0 0 0) (vec 2 0 0) (vec 0 1 0) (vec 0 0 1), "length one")]

/-- Points in, out of and on a drilled adapter with a flange. -/
def places : List (P3 × Spot) := [
  (vec 0 0 30, .outside), (vec 0 0 40, .inside), (vec 0 0 (-2), .inside), (vec 39 0 (-2), .inside), (vec 39 0 2, .outside),
  (vec 0 6 30, .near), (vec 0 (6 + 1/1000000000) 30, .inside), (vec 0 (6 - 1/1000000000) 30, .outside),
  (vec 30 0 0, .near), (vec 0 0 60, .near), (vec 0 0 61, .outside)]

/-- On a grid of points, whether `place` says the same as the function by which the faces are found, wherever a point is not
close to the surface. -/
def sided (b : Built) : Bool := match b.shape with
  | .error _ => false
  | .ok s =>
    let steps := (List.range 5).map fun (i : Nat) => mkRat (13 * i - 26) 1 + 1/7
    steps.all fun x => steps.all fun y => steps.all fun z =>
      let d := s.side ⟨Rat.float x, Rat.float y, Rat.float (z + 26)⟩
      match b.place ⟨x, y, z + 26⟩ with
      | .inside => d < 1e-6
      | .outside => d > -1e-6
      | .near => false

/-- Runs the tests, tells of each that fails, and returns how many do. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, b, v) in known do
    match b.mesh (1 / 20000) with
    | .ok m => if !((m.volume - v).abs < 0.0004 * v) then
        failed := failed + 1; say s!"FAILED {name}: triangles about {m.volume}, not {v}"
    | .error why => failed := failed + 1; say s!"FAILED {name}: {why}"
    if !sided b then failed := failed + 1; say s!"FAILED {name}: a point on the wrong side"
  for (name, b, v) in known ++ bounded do
    if !holds b v then failed := failed + 1; say s!"FAILED the bounds of {name}: {b.told}, not {v}"
  -- Bounds that are wide are told as such.
  let wide := (adapter \ rod (vec (-60) 0 30) (vec 60 0 30) 6 : Built).told { cells := 20 }
  if !(wide.startsWith "volume between " && (wide.splitOn "the bounds are wide").length == 2) then failed := failed + 1; say s!"FAILED wide bounds: {wide}"
  let two := (adapter ∪ tapered.built.placed (vec 100 0 0) : Built).told
  if (two.splitOn "more than one loft").length < 2 then failed := failed + 1; say s!"FAILED two lofts: {two}"
  for (name, b) in others do
    if let .error why := b.mesh then failed := failed + 1; say s!"FAILED {name}: {why}"
    if !sided b then failed := failed + 1; say s!"FAILED {name}: a point on the wrong side"
  for (name, b, word) in refusals do
    match b.mesh with
    | .ok _ => failed := failed + 1; say s!"FAILED {name}: not refused"
    | .error why => if (why.why.splitOn word).length < 2 then failed := failed + 1; say s!"FAILED {name}: refused for {why}"
  let part : Built := (adapter ∪ rod (vec 0 0 (-5)) (vec 0 0 0) 40) \ rod (vec (-60) 0 30) (vec 60 0 30) 6
  for (p, spot) in places do
    if part.place p != spot then failed := failed + 1; say s!"FAILED the place of {repr p}: {repr (part.place p)}"
  match part.step "part" with
  | .ok s => if s.length < 1000 then failed := failed + 1; say "FAILED an empty STEP file"
  | .error why => failed := failed + 1; say s!"FAILED a STEP file: {why}"
  say s!"{3 * known.length + bounded.length + 2 + 2 * others.length + refusals.length + places.length + 1} checks of lofts with solids"
  return failed

end LoftBuiltTests
