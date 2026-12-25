import LeanKernel.LoftCells
import LeanKernel.LoftFeature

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

/-- A prism of side 40 cut off at a slope, at the height 60 on its axis, and an elbow whose skin leaves both ends at right angles. -/
def cutOff := Loft.through [.square 40 0, (Outline.rect 80 40 60).tilted 60 (axis := 90)]
def bend (r : Surd) : List Outline := [.circle r 0, ((Outline.circle r 60).tilted 45 (axis := 90)).moved 20 0]
def elbow := Loft.through (bend 15) (below := .square) (above := .square)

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

/-- Recipes with two and more lofts, with their volumes. -/
def several : List (String × Built × Rat) := [
  ("a square taper in a square taper", tapered \ Loft.through [.square 36 0, .square 16 60], 13440),
  ("what two lofts have in common", tapered ∩ Loft.through [.square 36 0, .square 16 60], 42560),
  ("a duct whose ends are those of its bore", adapter \ Loft.through [.square 34 0, .circle 12 60], 20883.8094),
  ("a duct whose bore goes on", adapter \ Loft.through [.square 34 (-1), .circle 12 61], 20927.9479),
  ("a drilled duct", (adapter \ Loft.through [.square 34 0, .circle 12 60]) \ rod (vec (-60) 0 30) (vec 60 0 30) 6, 20202.2478),
  ("a duct with two flanges", (adapter ∪ plate ∪ rod (vec 0 0 60) (vec 0 0 66) 25) \
    Loft.through [.square 34 (-10), .square 34 0, .circle 12 60, .circle 12 70] (skin := .straight), 70408.0740),
  ("two lofts beside each other", adapter ∪ tapered.built.placed (vec 100 0 0), 123744.7579),
  ("two lofts end to end", tapered.built ∪ tapered.built.placed (vec 0 0 0) (vec 1 0 0) (vec 0 (-1) 0) (vec 0 0 (-1)), 112000),
  ("a loft with two holes", hollow [.square 60 0, .square 40 60]
    [[(Outline.circle 8 (-1)).moved 9 9, (Outline.circle 5 61).moved 9 9], [(Outline.circle 8 (-1)).moved (-9) (-9), (Outline.circle 5 61).moved (-9) (-9)]], 135807.3292),
  ("a vase", hollow [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80] [[.circle 18 0, .circle 28 25, .circle 10 60, .circle 16 80]], 20104.4784),
  ("a pyramid with a pyramid out of it", hollow [.square 40 0, .point 0 0 60] [[.square 36 0, .point 0 0 54]], 8672),
  ("a prism cut off at a slope, drilled down", cutOff \ rod (vec 0 0 (-10)) (vec 0 0 110) 5, 91287.6110),
  ("a prism cut off at a slope, drilled across", cutOff \ rod (vec (-60) 0 10) (vec 60 0 10) 4, 93989.3807),
  ("an elbow with a flange", elbow ∪ rod (vec 0 0 (-5)) (vec 0 0 0) 25, 54147.2989),
  ("a hollow elbow", hollow (bend 15) [bend 12] (below := .square) (above := .square), 15958.7359),
  ("a loft in two parts that overlap", (tapered \ Solid.block (vec (-100) (-100) 40) (vec 100 100 100)) ∪
    (tapered \ Solid.block (vec (-100) (-100) (-100)) (vec 100 100 20)), 56000)]

/-- Recipes with two and more lofts that are refused, each with a word of the reason. -/
def refused : List (String × Built × String) := [
  ("two lofts whose skins cross", adapter ∪ tapered.built.placed (vec 10 0 0), "cross each other"),
  ("two lofts that share an edge", tapered \ Loft.through [.square 40 0, .square 18 60], "too close to tell"),
  ("two lofts askew", adapter ∪ tapered.built.placed (vec (-30) 0 20) (vec 0 1 0) (vec 0 0 1) (vec 1 0 0), "not in parallel planes"),
  ("a bore that ends in other planes", elbow \ Loft.through [.circle 12 (-1), .circle 12 30], "not in the same planes"),
  ("a hole outside", hollow [.square 40 0, .square 20 60] [[(Outline.circle 2 0).moved 50 0, (Outline.circle 2 60).moved 50 0]], "hole 1 is not inside"),
  ("a hole around", hollow [.square 40 0, .square 20 60] [[.square 44 0, .square 24 60]], "hole 1 is not inside"),
  ("a hole in a hole", hollow [.square 40 0, .square 20 60] [[.square 30 0, .square 10 60], [.square 20 0, .square 5 60]], "holes 1 and 2")]

/-- Whether the bounds on the volume hold `v`, which is known to a thousandth, and are no further apart than a five-thousandth of it. -/
def holds (b : Built) (v : Rat) : Bool := match b.volumeWithin with
  | .ok a => a.lo ≤ v + 1 / 1000 && v - 1 / 1000 ≤ a.hi && a.lo ≤ a.hi && (a.hi - a.lo) * 5000 ≤ a.lo
  | .error _ => false

/-- Points in, out of and on a drilled adapter with a flange. -/
def places : List (P3 × Spot) := [
  (vec 0 0 30, .outside), (vec 0 0 40, .inside), (vec 0 0 (-2), .inside), (vec 39 0 (-2), .inside), (vec 39 0 2, .outside),
  (vec 0 6 30, .near), (vec 0 (6 + 1/1000000000) 30, .inside), (vec 0 (6 - 1/1000000000) 30, .outside),
  (vec 30 0 0, .near), (vec 0 0 60, .near), (vec 0 0 61, .outside)]

/-- A loft that stands on the top of a plate. -/
def standing : Res Built := do
  let base := (Solid.block (vec (-20) (-20) (-5)) (vec 20 20 0)).called "base"
  return Built.solid base ∪ (← Loft.body [.square 40 0, .circle 15 60] (plane := ← base.faceFrame (.face "base.top")))

/-- Runs the tests, tells of each that fails, and returns how many do. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, b, v) in known ++ bounded ++ several do
    if !holds b v then failed := failed + 1; say s!"FAILED the bounds of {name}: {b.told}, not {Iv.decimalOf v 4}"
  -- Bounds that are wide are told as such.
  let wide := (adapter \ rod (vec (-60) 0 30) (vec 60 0 30) 6 : Built).told { cells := 20 }
  if !(wide.startsWith "volume between " && (wide.splitOn "the bounds are wide").length == 2) then failed := failed + 1; say s!"FAILED wide bounds: {wide}"
  for (name, b, word) in refused do
    if (b.told.splitOn word).length < 2 then failed := failed + 1; say s!"FAILED {name}: {b.told}"
  match standing with
  | .ok b => if !holds b (757447579 / 10000) then failed := failed + 1; say s!"FAILED a loft on a face: {b.told}"
  | .error why => failed := failed + 1; say s!"FAILED a loft on a face: {why.why}"
  let part : Built := (adapter ∪ rod (vec 0 0 (-5)) (vec 0 0 0) 40) \ rod (vec (-60) 0 30) (vec 60 0 30) 6
  for (p, spot) in places do
    if part.place p != spot then failed := failed + 1; say s!"FAILED the place of {repr p}: {repr (part.place p)}"
  say s!"{known.length + bounded.length + several.length + refused.length + 2 + places.length} checks of lofts with solids"
  return failed

end LoftBuiltTests
