import LeanKernel.Cutting

/-!
# Tests of recipes over few surfaces

In this file we test `Solid.fewer`, which writes the recipe of a revolved or extruded outline anew over the surfaces that bound it. The new
recipe has to hold the same points, near every corner and side too, and its boundary the same faces with the same names.

## Tags

test, recipe, outline, revolve, extrude
-/

open LeanKernel Solid

namespace FewerTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)
def corners (l : List P2) : P2 × List Leg := (l.headD (0, 0), l.tail.map .to)

/-- How many surfaces a recipe has. -/
def count (s : Solid) : Nat := (s.surfsOf.foldl (fun l t => if l.any fun u => (t.same u).isSome then l else t :: l) []).length

/-- Points of the plane by which two recipes of an outline are compared: a grid over the outline and past it, and some near each
corner and each middle of a side, on every side of it. -/
def places (start : P2) (legs : List Leg) : List (Rat × Rat) :=
  let mid := fun (x : Surd) => (Iv.ofSurd x).lo
  let ends : List (Rat × Rat) := (start :: legs.map Leg.stop).map fun (x, y) => (mid x, mid y)
  let size := ends.foldl (fun m (x, y) => max m (max x.abs y.abs)) 1
  let middles := (ends.zip ends.tail).map fun ((a, b) : (Rat × Rat) × (Rat × Rat)) => ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
  let ways : List Rat := [-1, 0, 1]
  let near := (ends ++ middles).flatMap fun (x, y) => [size / 50, size / 3000].flatMap fun r => ways.flatMap fun a => ways.map fun b =>
    (x + r * (a + mkRat 1 7), y + r * (b - mkRat 1 11))
  let step := fun (k n : Nat) => size * (mkRat k 12 - mkRat 5 4 + mkRat 1 n)
  near ++ (List.range 31).flatMap fun i => (List.range 31).map fun j => (step i 1013, step j 1019)

/-- Whether `s` and `t` hold the same of the points over `l`, which are taken about the z axis where `half`. -/
def agree (half : Bool) (s t : Solid) (l : List (Rat × Rat)) : Bool := l.all fun (x, y) =>
  let p := if half then vec (.ofRat x.abs * q 3 5) (.ofRat x.abs * q 4 5) (.ofRat y) else vec (.ofRat x) (.ofRat y) (q 1 3)
  s.holds p == t.holds p

/-- The volume of the solid, where it has a closed form, and the names of the two faces at each edge, in order. -/
def faces (s : Solid) : Option (Option String × List (List (List String))) := do
  let x : Body := .of "" (s.called "cut")
  let b ← x.boundary.get.toOption
  let l := (b.edgeNaming x.solid).map fun l => (l.map (·.sure)).mergeSort (toString · ≤ toString ·)
  return (x.measures.get.toOption.map (toString ·.volume), l.mergeSort (toString · ≤ toString ·))

/-- A part that the outline of the solid runs through on all sides. -/
def slab : Solid := block (vec (-4) (-3) (-2)) (vec 9 8 7)

/-- Outlines with the number of surfaces that they sweep: turned about the axis, or drawn up. -/
def outlines : List (String × Bool × (P2 × List Leg) × Nat) := [
  ("a step", true, corners [(0, 0), (2, 0), (2, 3), (5, 3), (5, 6), (0, 6), (0, 0)], 5),
  ("two teeth on each side", true, corners [(1, 0), (8, 0), (4, 2), (9, 4), (4, 6), (8, 8), (1, 8), (3, 4), (1, 0)], 8),
  -- The wall of the stem goes on below the ball, so something has to end it inside.
  ("a ball with a stem", true, ((0, -5), [.arc (0, 0) true (3, 4), .to (3, 6), .to (0, 6), .to (0, -5)]), 4),
  ("a ring", true, ((8, 1), [.arc (5, 1) true (8, 1)]), 1),
  ("a ring with a flat", true, ((8, 5), [.arc (5, 1) true (2, 5), .to (8, 5)]), 2),
  ("an L", false, corners [(0, 0), (6, 0), (6, 2), (2, 2), (2, 5), (0, 5), (0, 0)], 8),
  ("a star", false, corners [(0, 5), (-1, 1), (-5, 0), (-1, -1), (0, -5), (1, -1), (5, 0), (1, 1), (0, 5)], 10),
  ("a bite", false, ((0, 0), [.to (6, 0), .arc (6, 3) false (6, 6), .to (0, 6), .to (0, 0)]), 7)]

/-- An outline with corners in the twelve directions of triangles with sides 3, 4 and 5, at distances that follow from `seed`. -/
def star (seed : Nat) : List P2 :=
  let ways : List (Int × Int) := [(5, 0), (4, 3), (3, 4), (0, 5), (-3, 4), (-4, 3), (-5, 0), (-4, -3), (-3, -4), (0, -5), (3, -4), (4, -3)]
  let far := ((List.range 12).foldl (init := (seed, [])) fun (x, l) _ =>
    let x := (x * 1103515245 + 12345) % 2147483648
    (x, (x / 65536 % 9 + 1) :: l)).2
  let l := (ways.zip far).map fun ((x, y), r) => ((q (x * r) 5, q (y * r) 5) : P2)
  l ++ l.take 1

def checks : List (String × (Unit → Bool)) := [
  ("random outlines with twelve corners, turned and drawn up", fun _ => (List.range 40).all fun seed =>
    let (a, l) := corners (star seed)
    let (b, m) := corners ((star (seed + 100)).map fun (x, y) => (x + 10, y))
    let s := extrudedPath a l (-1) 1
    (s.fewer? false).any (fun t => count t ≤ 14 && agree false s t (places a l)) && match revolvedPath b m with
      | .ok s => (s.fewer? true).any fun t => count t ≤ 12 && agree true s t (places b m)
      | .error _ => false),
  ("two sides on one surface with names of their own keep the recipe that tells them apart", fun _ =>
    let (a, l) := corners [(0, 0), (6, 0), (6, 3), (4, 3), (4, 1), (2, 1), (2, 3), (0, 3), (0, 0)]
    let s := extrudedPath a l 0 1 ["floor", "right", "ear", "in1", "seat", "in2", "ear2", "left"]
    let t := extrudedPath a l 0 1 ["floor", "right", "ear", "in1", "seat", "in2", "ear", "left"]
    (s.fewer? false).isNone && (t.fewer? false).any (count · == 9)),
  ("a corner that is rounded needs a surface beside those that bound the part", fun _ =>
    let (a, l) : P2 × List Leg := ((0, 0), [.to (6, 0), .to (6, 4), .arc (4, 4) true (4, 6), .to (0, 6), .to (0, 0)])
    let s := extrudedPath a l 0 1
    (s.fewer? false).any fun t => count t == 8 && count t ≤ count s && agree false s t (places a l)),
  ("a convex outline is one part with a box", fun _ =>
    let (a, l) := corners [(2, 0), (6, 1), (5, 4), (2, 5), (2, 0)]
    let one := fun (n : Nat) (s : Solid) => match s.bare with | .prim sides box => sides.length == n && box.isSome | _ => false
    let (b, m) := corners [(2, 0), (6, 0), (5, 4), (2, 4), (2, 0)]
    ((extrudedPath b m 0 1).fewer? false).any (one 6) &&
      match revolvedPath a l with | .ok s => (s.fewer? true).any (one 4) | .error _ => false),
  ("a conic arc keeps its recipe", fun _ =>
    let s := extrudedPath (0, 0) [.to (6, 0), .bend (6, 6) 1 (0, 6), .to (0, 0)] 0 1
    (s.fewer? false).isNone),
  ("a sum of roots for a radius", fun _ =>
    let (a, l) : P2 × List Leg := ((0, 0), [.to (.sqrtRat 2 + 1, 0), .to (.sqrtRat 2 + 1, .sqrtRat 3), .to (0, 2), .to (0, 0)])
    match revolvedPath a l with
    | .ok s => (s.fewer? true).any fun t => count t == 3 && agree true s t (places a l)
    | .error _ => false)]

/-- Runs the tests and returns how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, half, (start, legs), n) in outlines do
    let ok := match (if half then revolvedPath start legs else .ok (extrudedPath start legs (-1) 1)) with
      | .error _ => false
      | .ok s => match s.fewer? half with
        | none => false
        | some t =>
          let old := [slab ∩ s, slab \ s].map faces
          count t == n && agree half s t (places start legs) && old.all (·.isSome) && [slab ∩ t, slab \ t].map faces == old
    if !ok then
      failed := failed + 1
      say s!"FAILED the recipe over few surfaces: {name}"
  for (name, check) in checks do
    if !check () then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{outlines.length + checks.length} checks of recipes over few surfaces"
  return failed

end FewerTests
