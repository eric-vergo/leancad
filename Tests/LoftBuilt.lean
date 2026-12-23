import LeanKernel.LoftCells

/-!
# Tests of lofts joined to solids, cut by them and intersected with them

In this file the bounds of `Loft.Built.volumeWithin` are tested to hold the volume that is known from a closed form or was
integrated outside the kernel over the cross-sections, and to be close together. Points are looked at by `Loft.Built.place`.
The triangles of the same recipes are tested in `LoftShownTests.lean`.

## Tags

loft, boolean operation, test, volume, bounds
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
def known : List (String × Built × Rat) := [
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
def bounded : List (String × Built × Rat) := [
  ("a blind hole", adapter \ rod (vec 0 0 40) (vec 0 0 100) 5, 66173.9616),
  ("a counterbore", (adapter \ rod (vec 0 0 (-10)) (vec 0 0 100) 5) \ rod (vec 0 0 50) (vec 0 0 100) 10, 60676.1745),
  ("a square hole", adapter \ Solid.block (vec (-4) (-4) (-1)) (vec 4 4 61), 63904.7579),
  ("a countersink", adapter \ Solid.frustum (vec 0 0 50) (vec 0 0 61) 2 11, 66403.9988),
  ("a drill and a flange", (adapter ∪ rod (vec 0 0 (-5)) (vec 0 0 0) 40) \ rod (vec 0 0 (-10)) (vec 0 0 100) 5, 87772.4110),
  ("a loft that lies, and a drill across it", Built.placed adapter (vec 0 0 0) (vec 0 1 0) (vec 0 0 1) (vec 1 0 0) \ rod (vec 30 (-60) 0) (vec 30 60 0) 6, 63805.1248)]

/-- Whether the bounds on the volume hold `v`, which is known to a thousandth, and are no further apart than a five-thousandth of it. -/
def holds (b : Built) (v : Rat) : Bool := match b.volumeWithin with
  | .ok a => a.lo ≤ v + 1 / 1000 && v - 1 / 1000 ≤ a.hi && a.lo ≤ a.hi && (a.hi - a.lo) * 5000 ≤ a.lo
  | .error _ => false

/-- Points in, out of and on a drilled adapter with a flange. -/
def places : List (P3 × Spot) := [
  (vec 0 0 30, .outside), (vec 0 0 40, .inside), (vec 0 0 (-2), .inside), (vec 39 0 (-2), .inside), (vec 39 0 2, .outside),
  (vec 0 6 30, .near), (vec 0 (6 + 1/1000000000) 30, .inside), (vec 0 (6 - 1/1000000000) 30, .outside),
  (vec 30 0 0, .near), (vec 0 0 60, .near), (vec 0 0 61, .outside)]

/-- Runs the tests, tells of each that fails, and returns how many do. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, b, v) in known ++ bounded do
    if !holds b v then failed := failed + 1; say s!"FAILED the bounds of {name}: {b.told}, not {Iv.decimalOf v 4}"
  -- Bounds that are wide are told as such.
  let wide := (adapter \ rod (vec (-60) 0 30) (vec 60 0 30) 6 : Built).told { cells := 20 }
  if !(wide.startsWith "volume between " && (wide.splitOn "the bounds are wide").length == 2) then failed := failed + 1; say s!"FAILED wide bounds: {wide}"
  let two := (adapter ∪ tapered.built.placed (vec 100 0 0) : Built).told
  if (two.splitOn "more than one loft").length < 2 then failed := failed + 1; say s!"FAILED two lofts: {two}"
  let part : Built := (adapter ∪ rod (vec 0 0 (-5)) (vec 0 0 0) 40) \ rod (vec (-60) 0 30) (vec 60 0 30) 6
  for (p, spot) in places do
    if part.place p != spot then failed := failed + 1; say s!"FAILED the place of {repr p}: {repr (part.place p)}"
  say s!"{known.length + bounded.length + 2 + places.length} checks of lofts with solids"
  return failed

end LoftBuiltTests
