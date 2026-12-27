import LeanKernel.LoftShown
import Tests.LoftBuilt

/-!
# Tests of the triangles and files of lofts with solids

In this file the triangles of a recipe (`Loft.Built.mesh`) are tested to close up, and to bound the volume that is known
(`Tests/LoftBuilt.lean`). The side on which a point is by the function that the faces are found with is compared with
`Loft.Built.place`, which goes by exact signs and enclosures. The triangles and the files are in floating point, so this is
no part of `lake exe tests`.

## Tags

loft, boolean operation, test, mesh, STEP
-/

open LeanKernel LeanKernel.Loft LoftBuiltTests

namespace LoftShownTests

/-- A square prism, 40 wide and 10 high, that is a loft. -/
def slab : Built := (Loft.through [.square 40 0, .square 40 10] (skin := .straight)).built
/-- A length that is thinner than corners are told apart in a solid as large as `slab`. -/
def thin : Rat := 3 / 100000

/-- Recipes of which only the triangles are tested, not the volume. -/
def others : List (String × Built) := [
  ("a hollow elbow", hollow (bend 15) [bend 12] (below := .square) (above := .square)),
  ("a drilled elbow", elbow \ rod (vec (-60) 0 20) (vec 60 0 20) 4),
  ("a prism cut off at a slope", cutOff),
  ("a drill as wide as the end", adapter \ rod (vec 0 0 40) (vec 0 0 61) 15),
  ("a drill as wide as the end, all the way", adapter \ rod (vec 0 0 (-1)) (vec 0 0 61) 15),
  ("a pin as wide as the end, from within", adapter ∪ rod (vec 0 0 40) (vec 0 0 80) 15),
  ("a drilled pyramid", (Loft.through [.square 40 0, .point 0 0 60]).built \ rod (vec (-60) 0 20) (vec 60 0 20) 4),
  ("a spindle", Loft.through [.point 0 0 0, .circle 20 30, .square 20 60, .point 0 0 90]),
  ("a loft with two holes", hollow [.square 60 0, .square 40 60]
    [[(Outline.circle 8 (-1)).moved 9 9, (Outline.circle 5 61).moved 9 9], [(Outline.circle 8 (-1)).moved (-9) (-9), (Outline.circle 5 61).moved (-9) (-9)]]),
  ("a hollow vase", hollow [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80] [[.circle 18 0, .circle 28 25, .circle 10 60, .circle 16 80]]),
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
  ("a countersunk hole", (adapter \ Solid.frustum (vec 0 0 50) (vec 0 0 61) 2 11) \ rod (vec 0 0 (-1)) (vec 0 0 61) 4),
  ("a block a little higher than the loft it is joined to", slab ∪ Solid.block (vec 0 (-10) 0) (vec 30 10 (10 + thin)))]

def refusals : List (String × Built × String) := [
  ("a loft that is refused", Loft.through [.square 40 0] ∪ Solid.ball (vec 0 0 0) 1, "fewer than two outlines"),
  ("a solid that is refused", adapter ∪ Solid.ball (vec 0 0 0) 0, "no radius"),
  ("a pocket that leaves a thin floor", slab \ Solid.block (vec (-10) (-10) thin) (vec 10 10 20), "triangles"),
  ("a block a thin gap above a loft", slab ∪ Solid.block (vec (-10) (-10) (10 + thin)) (vec 10 10 20), "triangles"),
  ("nothing left", adapter ∩ Solid.ball (vec 100 0 0) 10, "nothing is left"),
  ("an elliptic hole", adapter \ Solid.prim [(.tube (vec 0 0 0) (vec 3 0 0) (vec 0 5 0), false)] none, "elliptic cylinder"),
  ("without end", adapter ∪ Solid.prim [(.plane (vec 0 0 1) 0, false)] none, "without end"),
  ("a frame that is not right-handed", Built.placed adapter (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 (-1)), "right-handed"),
  ("a frame that is longer", Built.placed adapter (vec 0 0 0) (vec 2 0 0) (vec 0 1 0) (vec 0 0 1), "length one")]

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
    let v := Rat.float v
    match b.mesh (1 / 4000) with
    | .ok m => if !((m.volume - v).abs < 0.002 * v) then
        failed := failed + 1; say s!"FAILED {name}: triangles about {m.volume}, not {v}"
    | .error why => failed := failed + 1; say s!"FAILED {name}: {why}"
    if !sided b then failed := failed + 1; say s!"FAILED {name}: a point on the wrong side"
  for (name, b) in others do
    if let .error why := b.mesh then failed := failed + 1; say s!"FAILED {name}: {why}"
    if !sided b then failed := failed + 1; say s!"FAILED {name}: a point on the wrong side"
  for (name, b, word) in refusals do
    match b.mesh with
    | .ok _ => failed := failed + 1; say s!"FAILED {name}: not refused"
    | .error why => if (why.why.splitOn word).length < 2 then failed := failed + 1; say s!"FAILED {name}: refused for {why}"
  let part : Built := (adapter ∪ rod (vec 0 0 (-5)) (vec 0 0 0) 40) \ rod (vec (-60) 0 30) (vec 60 0 30) 6
  match part.step "part" with
  | .ok s => if s.length < 1000 then failed := failed + 1; say "FAILED an empty STEP file"
  | .error why => failed := failed + 1; say s!"FAILED a STEP file: {why}"
  say s!"{2 * known.length + 2 * others.length + refusals.length + 1} checks of the triangles of lofts with solids"
  return failed

end LoftShownTests
