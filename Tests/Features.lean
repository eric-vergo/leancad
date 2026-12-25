import LeanKernel.Several
import LeanKernel.Outlined
import Examples.Features.PuzzleCube
import LeanKernel.Planes

/-!
# Tests of features, of the names they give and of what is picked by name

In this file we collect the tests of parts written as chains of features. Each of the ordinary parts in `parts` is made in
several sizes. What it picks by name is compared with a rule on points that is known to be right for that size, and where
a size takes the edge away, or makes two of it, the pick has to be refused.

## Tags

feature, name, pick, body, split, test
-/

open LeanKernel Solid

namespace FeatureTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)

/-- The solid of `s`, named as the feature `f`. -/
def of (f : String) (s : Solid) : Res Solid := feature (return s) f

/-- An ordinary part up to the feature that picks, for a size of it. -/
structure Case where
  name : String
  part : Surd → Res Solid
  pick : List EdgePick
  /-- Whether the point of an edge (`Edge.mark`) is that of one that the pick means, for a size. -/
  right : Surd → P3 → Bool
  /-- The sizes in which the edges are there. -/
  sizes : List Surd
  /-- The sizes in which they are not, or not as many. -/
  lost : List Surd := []
  /-- The size of the round to try, 0 for none. -/
  round : Surd := q 1 8

/-- An L of two blocks that are flush on three sides, with an upright of the thickness `t`. -/
def bracket (t : Surd) : Res Solid := feature (name := "wall") do
  return (← of "base" (block (vec 0 0 0) (vec 8 4 1))) ∪ block (vec 0 0 0) (vec t 4 6)

def plate (x y : Surd) : Res Solid := of "plate" (block (vec 0 0 0) (vec x y 1))

def hexagon (r : Surd) : List P2 :=
  let h := r * root 3 / 2
  [(r, 0), (r / 2, h), (-(r / 2), h), (-r, 0), (-(r / 2), -h), (r / 2, -h)]

def parts : List Case := [
  { name := "a block whose width changes"
    part := fun w => of "base" (block (vec 0 0 0) (vec w 2 1))
    pick := [.edge "base.top" "base.right"]
    right := fun w p => p.x == w && p.z == 1
    sizes := [q 1 2, 3, 7] },
  { name := "a plate with a hole that moves towards its edge"
    part := fun x => do return (← plate 8 4) \ (← of "hole" (cylinder (vec x 2 (-1)) (vec x 2 2) 1))
    pick := [.edge "hole.wall" "plate.top"]
    right := fun x p => p.z == 1 && (p.x - x) * (p.x - x) + (p.y - 2) * (p.y - 2) == 1
    sizes := [2, 4, q 13 2, q 15 2]
    lost := [10] },
  { name := "an L-bracket whose upright changes: the corner inside"
    part := bracket
    pick := [.edge "base.top" "wall.right"]
    right := fun t p => p.x == t && p.z == 1
    sizes := [q 1 2, 2, 5]
    lost := [8, 9] },
  { name := "an L-bracket: the upper edge of the upright, whose sides are flush with the base"
    part := bracket
    pick := [.edge "wall.top" "wall.front", .edge "wall.top" "wall.back"]
    right := fun _ p => p.z == 6 && (p.y == 0 || p.y == 4)
    sizes := [q 1 2, 2, 5, 9] },
  { name := "an L-bracket: the front edge of the base, not the one of the upright"
    part := bracket
    pick := [.edge "base.top" "base.front"]
    right := fun t p => p.z == 1 && p.y == 0 && t.lt p.x
    sizes := [q 1 2, 2, 5]
    lost := [8] },
  { name := "a pocket of changing depth: the edges round its floor"
    part := fun d => do return (← plate 8 6) \ (← of "pocket" (block (vec 1 1 (1 - d)) (vec 7 5 2)))
    pick := [.around "pocket.bottom" 4]
    -- The upright edges of the plate have their middles at half its height too.
    right := fun d p => p.z == 1 - d && Surd.lt 0 p.x && p.x.lt 8
    sizes := [q 1 4, q 1 2, q 3 4]
    lost := [1, 2]
    round := q 1 8 },
  { name := "a slot across a block: the edge left of it, told by where it ends"
    part := fun x => do return (← plate 8 4) \ (← of "slot" (block (vec x (-1) (q 1 2)) (vec (x + 1) 5 2)))
    pick := [.edge "plate.top" "plate.front" (ends := ["slot.left"])]
    right := fun x p => p.z == 1 && p.y == 0 && p.x.lt x
    sizes := [1, 3, 6]
    lost := [0, -1, 9] },
  { name := "a slot across a block: the second edge, told by its place"
    part := fun x => do return (← plate 8 4) \ (← of "slot" (block (vec x (-1) (q 1 2)) (vec (x + 1) 5 2)))
    pick := [.edge "plate.top" "plate.front" (nth := 2) (count := 2)]
    right := fun x p => p.z == 1 && p.y == 0 && x.lt p.x
    sizes := [1, 3, 6]
    lost := [0, 7, 9] },
  { name := "a boss that grows over a plate: its foot"
    part := fun r => do return (← plate 8 8) ∪ (← of "boss" (cylinder (vec 4 4 1) (vec 4 4 3) r))
    pick := [.edge "boss.wall" "plate.top"]
    right := fun r p => p.z == 1 && (p.x - 4) * (p.x - 4) + (p.y - 4) * (p.y - 4) == r * r
    sizes := [1, 2, q 7 2]
    lost := [6] },
  { name := "a row of holes, more of them in a wider plate: the third"
    part := fun n => do
      let k := (up n).floor.toNat
      feature (name := "holes") do return cuts (← plate (4 * n) 4) (numbered ((List.range k).map fun (i : Nat) =>
        let x : Surd := .ofRat (4 * i + 2)
        cylinder (vec x 2 (-1)) (vec x 2 2) 1))
    pick := [.edge "holes.3.wall" "plate.top"]
    right := fun _ p => p.z == 1 && (p.x - 10) * (p.x - 10) + (p.y - 2) * (p.y - 2) == 1
    sizes := [3, 4, 5]
    lost := [2] },
  { name := "a stepped shaft: the shoulder"
    part := fun r => feature (name := "neck") do
      return (← of "rod" (cylinder (vec 0 0 0) (vec 0 0 4) 2)) ∪ cylinder (vec 0 0 4) (vec 0 0 8) r
    pick := [.edge "neck.wall" "rod.top"]
    right := fun r p => p.z == 4 && p.x * p.x + p.y * p.y == r * r
    sizes := [q 1 2, 1, q 3 2]
    lost := [2, 3] },
  { name := "a hexagon that grows: one upright edge"
    part := fun r => feature (name := "nut") do return extruded (hexagon r) 0 2
    pick := [.edge "nut.side1" "nut.side2"]
    right := fun r p => p.z == 1 && p.x == r / 2 && p.y.sign > 0
    sizes := [1, 2, 5] },
  { name := "a U-channel drawn in one outline: the corner inside, between two of its sides"
    part := fun t => feature (name := "channel") do
      return extruded [(0, 0), (6, 0), (6, 5), (6 - t, 5), (6 - t, t), (t, t), (t, 5), (0, 5)] 0 10
        ["floor", "right", "rim", "innerRight", "innerFloor", "innerLeft", "rim2", "left"]
    pick := [.edge "channel.innerFloor" "channel.innerLeft"]
    right := fun t p => p.x == t && p.y == t
    sizes := [q 1 2, 1, 2] },
  { name := "a counterbore that gets wider than a boss"
    part := fun r => do
      let drilled ← feature (name := "drilled") do return (← plate 8 8) \ cylinder (vec 4 4 (-1)) (vec 4 4 2) 1
      return drilled \ (← of "bore" (cylinder (vec 4 4 (q 1 2)) (vec 4 4 2) r))
    pick := [.edge "drilled.wall" "bore.bottom"]
    right := fun _ p => p.z == q 1 2 && (p.x - 4) * (p.x - 4) + (p.y - 4) * (p.y - 4) == 1
    sizes := [q 3 2, 2, 3]
    lost := [1, q 1 2] },
  { name := "a T of two flush blocks: the two corners under its bar"
    part := fun w => feature (name := "bar") do
      return (← of "stem" (block (vec (-w) 0 0) (vec w 2 4))) ∪ block (vec (-4) 0 4) (vec 4 2 5)
    pick := [.edge "stem.right" "bar.bottom", .edge "stem.left" "bar.bottom"]
    right := fun w p => p.z == 4 && (p.x == w || p.x == -w)
    sizes := [1, 2, 3]
    lost := [4, 5] },
  { name := "a heat sink: the root of the second fin"
    part := fun t => feature (name := "fins") do
      return unions ((← plate 10 4) :: numbered ((List.range 3).map fun (i : Nat) =>
        let x : Surd := .ofRat (3 * i + 1)
        block (vec x 0 1) (vec (x + t) 4 4)))
    pick := [.edge "fins.2.left" "plate.top"]
    right := fun _ p => p.x == 4 && p.z == 1
    sizes := [q 1 2, 1, 2]
    lost := [3] },
  { name := "a rod with a flat: the two edges of the flat"
    part := fun d => feature (name := "flat") do
      return (← of "rod" (cylinder (vec 0 0 0) (vec 0 0 6) 2)) ∩ halfSpace (vec 1 0 0) d
    pick := [.edge "flat.right" "rod.wall" (count := 2)]
    right := fun d p => p.x == d && p.z == 3
    sizes := [0, 1, q 3 2]
    lost := [2, 3]
    round := 0 },
  { name := "a cone on a block: its foot"
    part := fun r => do
      return (← plate 8 8) ∪ (← of "cone" (frustum (vec 4 4 1) (vec 4 4 3) r 1))
    pick := [.edge "cone.wall" "plate.top"]
    right := fun r p => p.z == 1 && (p.x - 4) * (p.x - 4) + (p.y - 4) * (p.y - 4) == r * r
    sizes := [q 1 2, 1, 2, 3]
    lost := [9]
    round := 0 },
  { name := "a pulley turned from one outline: the lower edge of its groove"
    part := fun d => feature (name := "pulley") do
      return revolved [(1, 0), (5, 0), (5, 1), (5 - d, 1), (5 - d, 3), (5, 3), (5, 4), (1, 4)]
        ["bottom", "rimBelow", "lower", "groove", "upper", "rimAbove", "top", "bore"]
    pick := [.edge "pulley.lower" "pulley.groove"]
    right := fun d p => p.z == 1 && p.x * p.x + p.y * p.y == (5 - d) * (5 - d)
    sizes := [q 1 2, 1, 3] },
  { name := "a cylinder that joins a block at an angle of a tee: its rims"
    part := fun r => do
      return (← of "run" (cylinder (vec (-5) 0 0) (vec 5 0 0) 2)) ∪ (← of "branch" (cylinder (vec 0 0 0) (vec 0 0 5) r))
    pick := [.edge "branch.wall" "branch.top"]
    right := fun _ p => p.z == 5
    sizes := [1, q 3 2, 2] },
  { name := "a hole through a round's place: a feature on a rounded part keeps the names under it"
    part := fun r => do
      let base ← plate 8 4
      let rounded ← feature (base.filletedOn [.edge "plate.top" "plate.right"] r) "rounded"
      return rounded \ (← of "hole" (cylinder (vec 2 2 (-1)) (vec 2 2 2) 1))
    pick := [.edge "hole.wall" "plate.top", .edge "rounded.plate:right&plate:top" "plate.top"]
    right := fun r p => p.z == 1 && (p.x == 8 - r || p.x == 2 && p.y == 3)
    sizes := [q 1 4, q 1 2]
    round := 0 }]

/-- What is wrong with a case, by its sizes. -/
def Case.faults (c : Case) : List String :=
  (c.sizes.flatMap fun w => match c.part w with
    | .error e => [s!"{c.name}, size {w}: {e}"]
    | .ok s => match (Brep.make s).bind fun b => do return (b, ← b.pickEdges s c.pick) with
      | .error e => [s!"{c.name}, size {w}: {e}"]
      | .ok (b, l) =>
        let wanted := (b.edges.zipIdx.filter fun (e, _) => c.right w e.mark).map (·.2)
        let faces := b.faceNames s
        (if l.all wanted.contains && wanted.all l.contains && !l.isEmpty then [] else
          [s!"{c.name}, size {w}: picks {l.filterMap fun k => (b.edges[k]?).map (·.mark)}"]) ++
        (if faces.all (!·.isEmpty) then [] else [s!"{c.name}, size {w}: a face without a name"]) ++
        (if w != c.sizes.headD 0 || c.round.isZero then [] else
          match s.filletedOn c.pick c.round, s.filleted (c.right w) c.round with
          | .ok x, .ok y => if reprStr x.bare == reprStr y.bare then [] else [s!"{c.name}, size {w}: another round"]
          | .error x, .error y => [s!"{c.name}, size {w}: refused, {x} and {y}"]
          | _, _ => [s!"{c.name}, size {w}: the rounds differ"])) ++
  c.lost.flatMap fun w => match (c.part w).bind fun s => do (← Brep.make s).pickEdges s c.pick with
    | .error _ => []
    | .ok _ => [s!"{c.name}, size {w}: an edge is picked that is not the one meant"]

/-- The sentence of a refusal, and the feature it names. -/
def told {α : Type} : Res α → Option (String × Option String)
  | .error e => some (e.why, e.feature)
  | .ok _ => none

def base : Res Solid := feature do return block (vec 0 0 0) (vec 4 3 2)
def flat : Res Solid := feature do return block (vec 0 0 0) (vec 4 3 0)
def onFlat : Res Solid := feature do return (← flat) ∪ ball (vec 0 0 0) 1
def flush : Res Solid := feature do return (← base) ∪ block (vec 4 0 0) (vec 8 3 2)
def cone : Res Solid := feature do return frustum (vec 0 0 0) (vec 1 1 1) 2 1
def cube : Res Solid := feature do return block (vec (-3) (-3) (-3)) (vec 3 3 3)
def lid : Res Solid := feature do return halfSpace (vec 0 0 (-1)) (-1)
def side : Res Solid := feature do return halfSpace (vec (-1) 0 0) (-1)
def top : Res Bodies := feature do (← cube).split (← lid)
def right : Res Bodies := feature do (← top).split (← side) (only := ["top.inside"])
def dimpled : Res Bodies := feature do (← right).on "top.outside" fun s => return s \ ball (vec 0 0 (-3)) 1
def missed : Res Bodies := feature do (← top).split (ball (vec 9 9 9) 1)

/-- The volumes of the bodies of `b`, by their names. -/
def volumes (b : Res Bodies) : Option (List (String × String)) := do
  (← b.toOption).list.mapM fun x => do return (x.name, toString (← x.measures.get.toOption).volume)

/-- The names of the faces of `s`. -/
def faces (s : Res Solid) : Option (List (List String)) := do
  let s ← s.toOption
  return (← (Brep.make s).toOption).faceNames s

/-- The middles of the edges of `s` that `l` picks. -/
def picked (s : Res Solid) (l : List EdgePick) : Res (List P3) := do
  let s ← s
  let b ← Brep.make s
  return (← b.pickEdges s l).filterMap fun k => (b.edges[k]?).map (·.mark)

/-- A post in a pocket of a plate, as high as the plate, and a slot across at `x`. -/
def slotted (x : Surd) : Res Solid := feature (name := "slot") do
  let plate ← of "plate" (block (vec 0 0 0) (vec 20 10 4))
  let pocket ← feature (return plate \ block (vec 8 (-1) 1) (vec 18 11 5)) "pocket"
  let post ← feature (return pocket ∪ block (vec 11 2 1) (vec 15 8 4)) "post"
  return post \ block (vec x (-1) 3) (vec (x + 1) 11 5)

/-- Two blocks of one feature on a plate, up to the heights `h` and `k`. -/
def lugs (h k : Surd) : Res Solid := feature do
  return (← of "plate" (block (vec 0 0 0) (vec 20 10 4))) ∪
    (block (vec 2 2 1) (vec 5 8 h) ∪ block (vec 12 2 1) (vec 15 8 k))

/-- A roof of two slopes with a trough across, the slopes in the order of `l`. -/
def roof (l : List Solid) : Res Solid := feature do
  return l.foldl (· ∩ ·) (block (vec 0 0 0) (vec 6 20 10)) \ block (vec 0 8 1) (vec 6 10 10)

/-- Two ribs on a floor that are level in front, with a round at the foot of the first. -/
def foot : Res Solid := feature do
  let floor ← of "floor" (block (vec 0 0 0) (vec 20 4 1))
  let one ← feature (return floor ∪ block (vec 4 0 1) (vec 6 4 5)) "one"
  let two ← feature (return one ∪ block (vec 14 0 1) (vec 16 4 5)) "two"
  two.filletedOn [.edge "one.right" "floor.top"] (q 1 2)

/-- A body in which a hole of radius `r` is drilled, and a later feature on the other body. -/
def drilledBody (r : Surd) : Res Bodies := feature do
  (← top).on "top.inside" fun s => return s \ cylinder (vec 0 0 0) (vec 0 0 4) r
def laterBody (r : Surd) : Res Bodies := feature do
  (← drilledBody r).on "top.outside" fun s => return s \ ball (vec 0 0 (-3)) 1

/-- How many edges of `s` there are, and how many of them the picks for a click (`Brep.edgePicks`) find again, each alone. -/
def clicks (s : Solid) : Res (Nat × Nat) := do
  let b ← Brep.make s
  let l := b.edgePicks s (List.range b.edges.length)
  let right ← l.zipIdx.filterM fun (p, k) => match p with
    | .ok p => return (← b.pickEdges s [p]) == [k]
    | .error _ => return false
  return (l.length, right.length)

/-- An L-shaped outline 8 wide and 8 deep with a corner at `(x, y)`, which is cut into several parts. -/
def ell (x y : Surd) : List P2 := [(x, y), (x + 8, y), (x + 8, y + 4), (x + 4, y + 4), (x + 4, y + 8), (x, y + 8)]
def square (x y a : Surd) : List P2 := [(x, y), (x + a, y), (x + a, y + a), (x, y + a)]
def floor (h : Surd) : Res Solid := feature do return block (vec 0 0 0) (vec 30 12 h)
def hump (x : Surd) : Res Solid := feature do return (← floor 1) ∪ block (vec x 0 1) (vec (x + 10) 12 8)

def checks : List (String × Bool) := [
  ("a part that was cut away gives no name to a face in the plane where it was",
    (picked (slotted 3) [.edge "plate.top" "slot.left"]).toOption == some [vec 3 5 4] &&
      (picked (slotted 12) [.edge "plate.top" "slot.left"]).toOption.isNone &&
      (picked (slotted 12) [.edge "post.top" "slot.left"]).toOption == some [vec 12 5 4]),
  ("each shape of a feature has names of its own, whichever of them shows",
    [(6, 3), (3, 6), (6, 6)].all fun ((h, k) : Surd × Surd) =>
      (picked (lugs h k) [.edge "lugs.top" "lugs.right"]).toOption.all (· == [vec 5 5 h]) &&
      (picked (lugs h k) [.edge "lugs.piece2.top" "lugs.piece2.right"]).toOption.all (· == [vec 15 5 k]) &&
      (picked (lugs h k) [.edge "lugs.top" "lugs.right"]).toOption.isSome == (h == 6)),
  ("a name that two faces of a recipe have picks nothing, also where one of them shows",
    let both := fun (h k : Surd) => feature (name := "part") do
      return (← of "plate" (block (vec 0 0 0) (vec 20 10 4))) ∪
        ((← of "lug" (block (vec 2 2 1) (vec 5 8 h))) ∪ (← of "lug" (block (vec 12 2 1) (vec 15 8 k))))
    [(6, 3), (3, 6), (6, 6)].all fun ((h, k) : Surd × Surd) =>
      (told (picked (both h k) [.edge "lug.top" "lug.right"])).any (·.1.startsWith "2 faces of the part can have the name lug.")),
  ("the edges between the two slopes of a roof do not depend on their order in the recipe",
    let l := [halfSpace (vec 1 0 1) 6, halfSpace (vec (-1) 0 1) 0]
    [l, l.reverse].all fun l => (picked (roof l) [.edge "roof.face" "roof.face" (nth := 1) (count := 2)]).toOption.isNone),
  ("the piece that a round makes has no name of a face that lies in the plane of its end",
    -- The names that the round's feature gives, and the edges between each and the front of a face.
    let made := ((faces foot).getD []).flatten.filter (·.startsWith "foot.")
    let to := fun (front : String) => made.filterMap fun t => (picked foot [.edge front t]).toOption
    !made.isEmpty && (to "two.front").isEmpty && (to "one.front").isEmpty),
  ("a refused step inside a body refuses the part, with the name of the feature",
    (told (drilledBody 0)).any (fun (why, f) => f == some "drilledBody" && (why.splitOn "no radius").length == 2) &&
      told (laterBody 0) == told (drilledBody 0) && (laterBody 1).toOption.isSome),
  ("a split by a refused tool is refused",
    (told (feature (do (← cube).split (cylinder (vec 0 0 0) (vec 0 0 4) 0) "cut") "cut" : Res Bodies)).isSome &&
      (told (feature (do return (← top).splitAs (cylinder (vec 0 0 0) (vec 0 0 4) 0) "cut" ["top.inside"]) "cut")).isSome),
  ("a click on any edge of an ordinary part writes a pick that finds that edge",
    [lugs 6 6, slotted 3, slotted 12, bracket 2, foot].all fun s => (s.bind clicks).toOption.any fun (n, k) => n == k && n > 0),
  ("each edge of a corner piece of the puzzle cube can be clicked, though one tool made three of its faces",
    (do clicks (← (← Examples.Features.PuzzleCube.front).body "top.inside.right.inside.back.inside")).toOption.any
      fun ((n, k) : Nat × Nat) => n == k && n > 0),
  ("a feature names the faces of a block",
    faces base == some [["base.right"], ["base.back"], ["base.top"], ["base.left"], ["base.front"], ["base.bottom"]]),
  ("a feature that is refused is named",
    (told flat).any fun (why, f) => f == some "flat" && why.startsWith "a block with a side of no length"),
  ("one on it is refused with the same reason and the same name", told onFlat == told flat),
  ("a feature that is left out gives the one before", reprStr (suppressed base onFlat) == reprStr base),
  ("names change nothing in a recipe", (base.toOption.map fun s => reprStr s.bare) == some (reprStr (block (vec 0 0 0) (vec 4 3 2)))),
  ("a face that is one with that of another feature is picked with it, or not at all",
    let pick := fun (l : List FacePick) => do let s ← flush; (← Brep.make s).pickFaces s l
    (told (pick [.face "base.top"])).any (·.1 == "the face base.top is one face with flush.top; pick them together by `also`") &&
      (pick [.face "base.top" (also := ["flush.top"])]).toOption.any (·.length == 1) &&
      (told (pick [.face "base.top" (also := ["flush.right"])])).any (·.1.endsWith "`also`")),
  ("a pick that finds another number of edges says what there is",
    (told (do (← base).filletedOn [.edge "base.top" "base.lid"] 1)).any
      (·.1 == "a round of radius 1 cannot be made: no edge between base.top and base.lid, where 1 is expected; there is no face base.lid") &&
    (told (do (← base).filletedOn [.around "base.top" 3] 1)).any
      (·.1 == "a round of radius 1 cannot be made: 4 edges of the face base.top, where 3 are expected")),
  ("edges on one line are counted the same way in a part that is turned about",
    -- Turned by half a turn about z, the first of the two is the one that was first.
    let slotted := fun (f : Rat) => do
      let b := (vec 0 0 0, vec 8 4 1); let c := (vec 2 (-1) (mkRat 1 2), vec 3 5 2)
      let turn := fun ((p, q) : P3 × P3) => if f == 1 then block p q else block (vec (-q.x) (-q.y) p.z) (vec (-p.x) (-p.y) q.z)
      return (← of "plate" (turn b)) \ (← of "slot" (turn c))
    let marks := fun (f : Rat) (a b : String) => ([1, 2].mapM fun n => do
      let s ← slotted f
      let b' ← Brep.make s
      let l ← b'.pickEdges s [.edge a b (nth := n) (count := 2)]
      return l.map fun k => ((b'.edges[k]?).map Edge.mark).getD (vec 0 0 0) : Res (List (List P3))).toOption
    marks 1 "plate.top" "plate.front" == (marks (-1) "plate.top" "plate.back").map (·.map (·.map fun (p : P3) => vec (-p.x) (-p.y) p.z))
      && (marks 1 "plate.top" "plate.front").any (·.flatten.length == 2)
      && marks 1 "plate.top" "plate.front" == (marks 1 "plate.front" "plate.top").map (·.reverse)),
  ("the two edges of a flat on a rod have no order",
    (told (do let s ← feature (do return cylinder (vec 0 0 0) (vec 0 0 6) 2 ∩ halfSpace (vec 1 0 0) 1) "rod"
              s.filletedOn [.edge "rod.piece2.right" "rod.wall" (nth := 1) (count := 2)] (q 1 8))).any
      fun (why, _) => (why.splitOn "no common line").length == 2),
  ("a chamfer of two sizes is measured from the face that is picked, and refused where none is",
    let made := fun (l : List FacePick) => do (← base).chamferedOn [.edge "base.top" "base.right"] (.two 1 (q 1 2)) l
    let right := fun (n : P3) (d : Surd) => do (← base).bevelled (fun p => p.x == 4 && p.z == 2) (facing n d) (.two 1 (q 1 2))
    let text := fun (s : Res Solid) => s.toOption.map fun s => reprStr s.bare
    text (made [.face "base.top"]) == text (right (vec 0 0 1) 2) && text (made [.face "base.right"]) == text (right (vec 1 0 0) 4) &&
      text (made [.face "base.top"]) != text (made [.face "base.right"]) &&
      (told (made [])).any (fun (why, _) => (why.splitOn "neither face").length == 2) &&
      (told (made [.face "base.left"])).isSome),
  ("a round leaves alone an edge on the same line that is not picked",
    let made := do
      let s ← feature (do return block (vec 0 0 0) (vec 8 4 2) \ block (vec 3 (-1) 1) (vec 5 5 3)) "bar"
      s.filletedOn [.edge "bar.top" "bar.front" (nth := 1) (count := 2)] (q 1 2)
    -- The round of radius 1/2 takes `(1 - π / 4) / 4` off for each unit of its length 3.
    (made.bind fun s => (Body.of "" s).measures.get).toOption.any fun r => toString r.volume == "221/4 + 3/16·π"),
  ("a round of a hollow edge and a ridge at once is that of one after the other, and leaves the ridge's other half",
    let bar := do
      let bar ← of "bar" (block (vec 0 0 0) (vec 20 6 6))
      return bar \ (← of "slot" (block (vec 8 (-1) 3) (vec 12 7 7)))
    let round := fun (l : List EdgePick) (s : Res Solid) => do (← s).filletedOn l 1
    let volume := fun (s : Res Solid) => (s.bind fun s => (Body.of "" s).measures.get).toOption.map (toString ·.volume)
    let hollow : EdgePick := .edge "slot.bottom" "slot.left"
    let ridge : EdgePick := .edge "bar.top" "bar.front" (nth := 1) (count := 2)
    -- The fill adds `1 - π / 4` for each unit of its length 6, and the round takes as much for each of its length 8.
    volume (round [hollow, ridge] bar) == some "646 + 1/2·π" && volume (round [ridge] (round [hollow] bar)) == some "646 + 1/2·π"),
  ("an edge that runs along two flush blocks has the names of both, however long each is",
    [2, 4, 6].all fun (w : Surd) => (do
      let b ← of "base" (block (vec 0 0 0) (vec w 3 2))
      let s ← feature (do return b ∪ block (vec w 0 0) (vec 8 3 2)) "flush"
      let b' ← Brep.make s
      return (← b'.pickEdges s [.edge "base.top" "base.front"]) == (← b'.pickEdges s [.edge "flush.top" "flush.front"]) : Res Bool).toOption
        == some true),
  ("the walls of a drawn slot, of a circle in two halves and of a plate with a bump have the names of their sides",
    let named := fun (l : List Leg) (start : Solid.P2) (names : List String) =>
      (faces (feature (do return extrudedPath start l 0 1 names) "p")).map (·.map fun l =>
        (l.map fun t => String.ofList (t.toList.drop 2)).mergeSort (· ≤ ·))
    let same := fun (a : Option (List (List String))) (b : List (List String)) => a.any fun a => a.all b.contains && b.all a.contains
    same (named [.to (4, 0), .arc (4, 1) true (4, 2), .to (0, 2), .arc (0, 1) true (0, 0)] (0, 0) ["low", "right", "up", "left"])
        [["low"], ["right"], ["up"], ["left"], ["top"], ["bottom"]] &&
      same (named [.arc (0, 0) true (-2, 0), .arc (0, 0) true (2, 0)] (2, 0) []) [["side1", "side2"], ["top"], ["bottom"]] &&
      same (named [.to (6, 0), .to (6, 4), .to (4, 4), .arc (3, 4) true (2, 4), .to (0, 4)] (0, 0) [])
        [["side1"], ["side2"], ["side3", "side5"], ["side4"], ["side6"], ["top"], ["bottom"]]),
  ("a side that crosses the line of an arc's chord outside the arc's circle is clear of the arc, and one that runs on into it is not",
    -- The arc from (5, 0) to (3, 4) has its chord on the line `2 x + y = 10`, which the side along `x = 0` crosses at (0, 10).
    let cap : Solid.Cap := ⟨⟨1, 0, 1, 0, 0, -25⟩, (3, 4), (5, 0), .inl ((0, 0), 25)⟩
    let clear := fun (p q : Solid.P2) => cap.clear (p, q) && cap.clear (q, p)
    let body := extrudePath (5, 0) [.arc (0, 0) true (3, 4), .to (0, 4), .to (0, 12), .to (-1, 12), .to (-1, 0)] 0 1
    clear (0, 4) (0, 12) && !clear (0, 4) (8, 0) && !clear (0, 0) (q 9 2, 2) && !clear (0, 4) (q 9 2, q 3 2) &&
      -- `18 + (25/2) arctan (4/3)`.
      ((Brep.make body).bind (·.measure)).toOption.any (·.volume.decimal? 6 == some "29.591190")),
  ("the flat side of a shape that one arc and one line close has the name of the line, extruded and revolved",
    [[Leg.arc (6, 0) true (9, -4)], [.arc (6, 0) true (9, -4), .to (9, 0)]].all fun l =>
      let flat := if l.length = 1 then ["shaft.flat"] else ["shaft.flat", "shaft.flat2"]
      let named := fun (s : Res Solid) => (faces (feature s "shaft")).any fun f => f.contains ["shaft.round"] && f.contains flat
      named (return extrudedPath (9, 4) l 0 1 ["round", "flat", "flat2"]) && named (revolvedPath (9, 4) l ["round", "flat", "flat2"])),
  ("a plate with a round notch in a side can be picked by its top, whichever way its outline is drawn",
    [((0, 0), [Leg.to (6, 0), .to (6, 4), .to (4, 4), .arc (3, 4) false (2, 4), .to (0, 4)], "side2"),
      ((0, 4), [.to (2, 4), .arc (3, 4) true (4, 4), .to (6, 4), .to (6, 0), .to (0, 0)], "side4")].all
        fun ((start, l, right) : Solid.P2 × List Leg × String) =>
          (picked (feature (return extrudedPath start l 0 1) "plate") [.edge "plate.top" s!"plate.{right}"]).toOption == some [vec 6 2 1]),
  ("where edges between the same faces cannot be told apart, a click gets no pick but the reason",
    ((feature (return extrudedPath (3, 4) [.arc (0, 0) true (3, -4)] 0 1) "shaft").bind fun s => do
      let b ← Brep.make s
      return (b.edgePicks s (List.range b.edges.length)).filterMap (told · |>.map (·.1))).toOption.any
        fun l => l.length == 2 && l.all (·.startsWith "2 edges are between shaft.side1 and shaft.side2, and neither")),
  ("an outline is one piece of its feature, with its holes, however many parts it is cut into",
    let two := feature (do return (extruded (ell 0 0) 0 5 \ extruded (square 1 1 1) 0 5 ["a", "b", "c", "d"]) ∪
      (extruded (ell 20 0) 0 5 \ extruded (square 21 1 1) 0 5 ["a", "b", "c", "d"]) ∪ cylinder (vec 40 0 0) (vec 40 0 5) 1) "f"
    let names := ((faces two).getD []).flatten
    ["f.top", "f.side6", "f.a", "f.piece2.top", "f.piece2.side6", "f.piece2.a", "f.piece3.wall", "f.piece3.top"].all names.contains &&
      !names.any (·.contains '*')),
  ("one outline, with holes or cut by other shapes, has no number",
    let one := feature (do return ((extruded (ell 0 0) 0 5 \ extruded (square 1 1 1) 0 5 ["a", "b", "c", "d"]) \
      cylinder (vec 6 1 (-1)) (vec 6 1 6) (1 / 2))) "f"
    ((faces one).getD []).flatten.eraseDups.mergeSort (· ≤ ·) ==
      ["f.a", "f.b", "f.bottom", "f.c", "f.d", "f.side1", "f.side2", "f.side3", "f.side4", "f.side5", "f.side6", "f.top", "f.wall"]),
  ("a pick on one of two outlines does not go to the other when that is the only one to be seen",
    let bosses := fun (x : Surd) => feature (do
      return (← hump x) ∪ (extruded (ell 3 3) 1 3 ∪ extruded (ell 15 3) 1 3)) "bosses"
    let pick := [EdgePick.edge "bosses.top" "bosses.side1"]
    (picked (bosses 14) pick).toOption == some [vec 7 3 3] && !(picked (bosses 2) pick).isOk &&
      (picked (bosses 2) [.edge "bosses.piece2.top" "bosses.piece2.side1"]).toOption == some [vec 19 3 3]),
  ("the ceiling of a slot does not take the place of a top drawn in the same feature",
    let both := fun (s t : Surd) => feature (do
      return ((← floor 4) \ extruded (ell 2 s) 1 2) ∪ extruded (ell 14 t) 0 2) "both"
    let pick := [EdgePick.edge "both.top" "floor.front"]
    (picked (both (-2) 3) pick).toOption == some [vec 6 0 2] && !(picked (both 3 (-2)) pick).isOk),
  ("a name that several shapes of a feature have, of which none is known to be a piece, picks nothing",
    let raw := feature (do return extrude (square 0 0 5) 0 5 ∪ extrude (square 10 0 5) 0 5) "raw"
    let seats := feature (do return (block (vec 0 0 0) (vec 5 5 5)).taggedOn (facing (vec 0 0 1) 5) "seat" ∪
      ((block (vec 9 0 0) (vec 14 5 5)).taggedOn (facing (vec 0 0 1) 5) "seat")) "seats"
    let walls := feature (do return extruded (ell 0 0) 0 5 \ extruded (square 1 1 1) 0 5) "walls"
    let refused := fun (s : Res Solid) (t : String) =>
      (told (do let s ← s; (← Brep.make s).pickFaces s [.face t])).any (·.1.startsWith "several pieces")
    refused raw "raw.top" && refused seats "seats.seat" && refused walls "walls.side1" && refused raw "raw.top*" &&
      (do let s ← walls; (← Brep.make s).pickFaces s [.face "walls.top"]).isOk),
  ("a grown part's face has no name of a part that faces the other way there",
    let part := feature (do return (← base) ∪ block (vec 1 0 2) (vec 2 3 5)) "rib"
    (faces (feature (do (← part).grown (1 / 2)) "grown")).any fun l =>
      l.contains ["base.top"] && l.contains ["rib.top"] && l.all fun t => !t.contains "rib.bottom"),
  ("an aslant cone has a wide end and a narrow one", faces cone == some [["cone.wall"], ["cone.narrow"], ["cone.wide"]]),
  ("a face's frame is right-handed, with its third vector out of the solid, also in a hole's floor",
    let frame := fun (s : Res Solid) (t : String) => (s.bind (·.faceFrame (.face t))).toOption
    let hole := feature (do return (← base) \ block (vec 1 1 1) (vec 2 2 3)) "hole"
    frame base "base.bottom" == some ⟨vec 0 0 0, vec 1 0 0, vec 0 (-1) 0, vec 0 0 (-1)⟩ &&
      frame base "base.right" == some ⟨vec 4 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩ &&
      frame hole "hole.bottom" == some ⟨vec 0 0 1, vec 1 0 0, vec 0 1 0, vec 0 0 1⟩),
  ("a cube cut twice: the bodies have their names, and their volumes make up the cube",
    volumes top == some [("top.inside", "72"), ("top.outside", "144")] &&
      volumes right == some [("top.inside.right.inside", "24"), ("top.inside.right.outside", "48"), ("top.outside", "144")]),
  ("a change of one body leaves the others",
    volumes dimpled == some [("top.inside.right.inside", "24"), ("top.inside.right.outside", "48"), ("top.outside", "144 - 2/3·π")]),
  ("a puzzle cube comes apart into 27 bodies of different names, every face named, whose volumes make up the cube",
    (do
      let l := (← Examples.Features.PuzzleCube.front).list
      let volume ← l.foldlM (init := Val.ofSurd 0) fun v x => do return v + (← x.measures.get).volume
      let named ← l.allM fun x => do return ((← x.boundary.get).faceNames x.solid).all fun f => !f.isEmpty
      return (l.length, (l.map (·.name)).eraseDups.length, toString volume, named,
        l.any (·.name == "top.inside.right.inside.back.inside")) : Res (Nat × Nat × String × Bool × Bool)).toOption
      == some (27, 27, "157464", true, true)),
  ("a split that misses every body is refused", (told missed).any (·.1 == "the tool goes through no body")),
  ("a body that is not there is refused with the names there are",
    (told (do (← top).on "top" fun s => return s)).any (·.1 == "there is no body top; the bodies are top.inside, top.outside")),
  ("the planes of two axes are right-handed frames, also moved and turned",
    [FaceFrame.xy, .xz, .yz, .offset .xz 3, .turned .xy, .turned .yz 2, .turned .xz (-1)].all (·.check.isOk) &&
      FaceFrame.xz.point (2, 3) == vec 2 0 3 && (FaceFrame.offset .xz 4).o == vec 0 (-4) 0 &&
      (FaceFrame.turned .xy (-1)).point (0, 1) == vec 1 0 0 && !({ FaceFrame.xy with k := vec 0 0 (-1) } : FaceFrame).check.isOk),
  ("the frame of a line in a plane has the line for its third vector, and the point to its right in front",
    let f := FaceFrame.xz.axis (5, 0) (0, 1)
    f.check.isOk && f.k == vec 0 0 1 && f.i == vec 1 0 0 && f.o == vec 5 0 0),
  ("a drawing on a plane beside another is placed there",
    -- The corner (1, 2) of the drawing at the height 3 over the plane y = 0 is at (1, -3, 2).
    ((Solid.extruded [(0, 0), (1, 0), (1, 2), (0, 2)] 0 3).onFrame .xz).toOption.any fun s =>
      (s.extent.map fun b => (b.lo.2.1, b.hi.2.1, b.hi.2.2)) == some (-3, 0, 2)),
  ("a remark stays through names and cuts, and is told once",
    let s := base.map (·.withRemarks ["loose"])
    let cut : Res Solid := do return (← feature s "a") \ (← feature (do return (← s) ∩ ball (vec 0 0 0) 1) "b")
    (cut.map (·.remarks)).toOption == some ["loose"] && (base.map (·.remarks)).toOption == some [])]

/-- Runs the tests and says how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, ok) in checks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  for c in parts do
    for fault in c.faults do
      failed := failed + 1
      say s!"FAILED {fault}"
  say s!"{checks.length} checks of features and names, and {parts.length} parts picked by name in {(parts.map fun c => c.sizes.length + c.lost.length).sum} sizes"
  return failed

end FeatureTests
