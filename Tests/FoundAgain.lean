import LeanKernel.FoundAgain
import LeanKernel.Cutting
import LeanKernel.Holes
import LeanKernel.Repeats

/-!
# Tests of faces and edges found again

In this file we change a part in the ways in which picks get lost, and find the picked faces and edges again. A row says which pick the
part before had, whether that pick still means the same in the part after, and the pick that is found for it, or that there is none.

Each pair of parts is built from its recipe. What looks like the old face and is another one is here too: the wall of a hole and that of a
rod with the same radius, a block that lies in the plane where a lower top was, and the next hole of a row that has now the old name.

## Tags

face, edge, name, pick, test
-/

open LeanKernel Solid

namespace FoundAgainTests

/-- What a pick of the part before has come to. -/
inductive Fate where
  /-- The pick still means the same face or edge. -/
  | stays
  /-- The pick is refused now, or means something else, and this one means what it meant. -/
  | now (pick : String)
  /-- The pick means something else now, though what it meant is there, and this one means that. -/
  | moved (pick : String)
  /-- The pick is refused now, and nothing is found. -/
  | lost
  /-- The pick means something now, and it is not told whether that is the old thing. -/
  | untold
  /-- One of the parts is refused, or the pick is wrong in the part before. -/
  | broken (why : String)
deriving BEq, Repr

/-- A pick in few words. -/
def edgeWords : EdgePick → String
  | .edge a b n k ends => s!"{a} | {b}" ++ (if n = 0 then "" else s!" no. {n}") ++ (if k = 1 then "" else s!" of {k}") ++
      String.join (ends.map (s!" to {·}"))
  | .around a n => s!"{n} around {a}"

@[inherit_doc edgeWords]
def faceWords : FacePick → String
  | .face a also n => " & ".intercalate (a :: also) ++ if n = 1 then "" else s!" x {n}"

/-- `fate old find again left words` is what a pick has come to. It meant the places `old`, and it means those of `find` now; `again` is
the pick found again, and `left` what it no longer means. -/
def fate {α : Type} (find : Res (List Nat)) (again : Res α) (same : Res (List Nat)) (left : List (Nat × Nat)) (words : α → String) : Fate :=
  match find, again with
  | .ok now, .ok p => if same.toOption.any (Brep.alike now) then .stays else if left.isEmpty then .now (words p) else .moved (words p)
  | .ok _, .error _ => .untold
  | .error _, .ok p => .now (words p)
  | .error _, .error _ => .lost

/-- The boundary of `s`, refused where it lists a surface or a face twice. That it never does is what the proofs suppose
(`Spec.foundEach`). -/
def made (s : Solid) : Res Brep := do
  let b ← Brep.make s
  let twice := b.surfs.zipIdx.any fun (r, i) => (b.surfs.drop (i + 1)).any fun t => (r.same t).isSome
  if twice || b.faceSides.eraseDups.length ≠ b.faceSides.length then refuse .invalid "a surface or a face is listed twice"
  return b

/-- What the pick `p` of a face of `s` has come to in `t`. -/
def face (s t : Res Solid) (p : FacePick) (keeps : Bool := false) : Fate :=
  let r : Res Fate := do
    let s ← s; let t ← t
    let b ← made s; let c ← made t
    let l ← b.pickFaces s [p]
    let find := c.pickFaces t [p]
    return fate find (b.facePickAgain c t p l keeps) (if keeps then b.facesKept c l else b.facesAgain c l)
      (b.facesLeft c l (find.toOption.getD [])) faceWords
  match r with | .ok f => f | .error e => .broken e.why

/-- What the pick `p` of edges of `s` has come to in `t`. -/
def edge (s t : Res Solid) (p : EdgePick) : Fate :=
  let r : Res Fate := do
    let s ← s; let t ← t
    let b ← made s; let c ← made t
    let l ← b.pickEdges s [p]
    let find := c.pickEdges t [p]
    return fate find (b.edgePickAgain c t p l) (b.edgesAgain c l) (b.edgesLeft c l (find.toOption.getD [])) edgeWords
  match r with | .ok f => f | .error e => .broken e.why

/-! ### The parts -/

def boxed (r : Res Solid) (a b : P3) (name : String) (joins : Bool) : Res Solid := feature (name := name) do
  let r ← r
  return if joins then r ∪ block a b else r \ block a b

/-- A plate of 60 by 40. -/
def plate (name : String := "plate") (high : Surd := 6) : Res Solid := feature (name := name) do
  return block (vec 0 0 0) (vec 60 40 high)
def cut (r : Res Solid) (a b : P3) (name : String := "cut1") : Res Solid := boxed r a b name false
def add (r : Res Solid) (a b : P3) (name : String := "add1") : Res Solid := boxed r a b name true
def stepped : Res Solid := add plate (vec 0 0 6) (vec 20 40 12)
def slotted (name : String := "plate") : Res Solid := cut (plate name) (vec 28 (-1) 3) (vec 32 41 7)
/-- A plate that ends at `x = 30`, with another block that fills some of its old place. -/
def shorter : Res Solid := add (cut plate (vec 30 (-1) (-1)) (vec 61 41 7)) (vec 40 0 0) (vec 60 40 6)
/-- A plate with a lower top, and another block with its top in the old plane. -/
def lowered : Res Solid := add (cut plate (vec 0 (-1) 5) (vec 60 41 7)) (vec 100 0 0) (vec 120 40 6)

/-- The plate with holes at some places. -/
def holed (l : List (Surd × Surd)) (r : Res Solid := plate) : Res Solid := feature (name := "hole1") do
  (← r).drilledOn (.face "plate.top") l (.through 4)
def row (r : Res Solid) (d : Surd) (n : Nat) (without : List String := []) : Res Solid := feature (name := "row1") do
  (← r).repeatedAlong ["hole1"] (vec d 0 0) 10 n (without := without) (name := "row1")

/-- A block of 4 by 3 by 2 with the name `seat` on one face. -/
def seated (n : P3) (d : Surd) (high : Surd := 2) : Res Solid := feature (name := "b") do
  return (block (vec 0 0 0) (vec 4 3 high)).taggedOn (facing n d) "seat"

/-- A truncated cone, a ring, a ball with a flat, and a rod with a ring's groove. -/
def cones (name : String) (high : Surd := 5) : Res Solid := feature (name := name) do
  return frustum (vec 0 0 0) (vec 0 0 high) 4 2
def ring (name : String) (r : Surd := 2) : Res Solid := feature (name := name) do return Solid.ring (vec 0 0 0) (vec 0 0 1) 8 r
def flat (name : String) (d : Surd := 3) : Res Solid := feature (name := name) do
  return ball (vec 0 0 0) 5 ∩ block (vec (-6) (-6) (-6)) (vec 6 6 d)
def grooved (name : String) : Res Solid := feature (name := name) do
  return cylinder (vec 0 0 (-5)) (vec 0 0 5) 8 \ Solid.ring (vec 0 0 0) (vec 0 0 1) 8 2

/-- Half of a rod, on one side of the plane `y = 0`, with its axis drawn up or down. -/
def halfRod (name : String) (back up : Bool) : Res Solid := feature (name := name) do
  let (o, z) := if up then (vec 0 0 0, vec 0 0 6) else (vec 0 0 6, vec 0 0 0)
  return cylinder o z 5 ∩ if back then block (vec (-9) 0 (-9)) (vec 9 9 9) else block (vec (-9) (-9) (-9)) (vec 9 0 9)

/-- A tube, and a rod that fills it. Their walls lie on one cylinder and end in the same circles. -/
def tube : Res Solid := feature (name := "p") do return cylinder (vec 0 0 0) (vec 0 0 6) 9 \ (cylinder (vec 0 0 0) (vec 0 0 6) 4).tagged "wall"
def rod : Res Solid := feature (name := "p") do return cylinder (vec 0 0 0) (vec 0 0 6) 4

/-- The body `body` of a cube of 10 that is cut at `z = h`, by a feature with the name `name`. -/
def half (name : String) (h : Surd) (body : Nat) : Res Solid := do
  let cube : Solid ← feature (name := "cube") do return block (vec 0 0 0) (vec 10 10 10)
  let parts ← (Bodies.mk [.of "" cube]).split (halfSpace (vec 0 0 1) h) [] name
  let some x := parts.list[body]? | refuse .invalid "no such body"
  parts.body x.name

/-! ### The table -/

def checks : List (String × Fate × Fate) := [
  ("a step with another name", face plate (plate "slab") (.face "plate.top"), .now "slab.top"),
  ("an edge of it", edge plate (plate "slab") (.edge "plate.top" "plate.left"), .now "slab.top | slab.left"),
  ("another name and another size at once", face plate (plate "slab" 8) (.face "plate.top"), .lost),
  ("another size", face plate (plate "plate" 8) (.face "plate.top"), .untold),
  ("a step deleted, its own face", face stepped plate (.face "add1.top"), .lost),
  ("a step deleted, a face of another", face stepped plate (.face "plate.right"), .stays),
  ("a top cut in two", face plate slotted (.face "plate.top"), .untold),
  ("a top cut in two, by its plane", face plate slotted (.face "plate.top") true, .stays),
  ("an edge cut in two", edge plate slotted (.edge "plate.top" "plate.front"), .lost),
  ("an edge that the cut does not reach", edge plate (slotted "slab") (.edge "plate.top" "plate.left"), .now "slab.top | slab.left"),
  ("a top with a flush neighbour", face plate (add plate (vec 60 0 0) (vec 80 40 6)) (.face "plate.top"), .lost),
  ("a top with a flush neighbour, by its plane",
    face plate (add plate (vec 60 0 0) (vec 80 40 6)) (.face "plate.top") true, .now "add1.top & plate.top"),
  ("a lower top and another block in its old plane", face plate lowered (.face "plate.top") true, .lost),
  ("a shorter plate and another block in its old place, by its plane", face plate shorter (.face "plate.top") true,
    .now "add1.top & plate.top"),
  ("the other half of a plate, which shares an edge with the first, by its plane",
    face (feature (name := "h") do return block (vec 0 0 0) (vec 30 40 6)) (feature (name := "h") do return block (vec 30 0 0) (vec 60 40 6))
      (.face "h.top") true, .untold),
  ("a part mirrored in place, by the plane that both share",
    face (feature (name := "h") do return block (vec 0 0 0) (vec 30 40 6)) (feature (name := "h") do return block (vec 0 0 6) (vec 30 40 12))
      (.face "h.top") true, .untold),
  ("a top with a hole more", face plate (holed [(10, 10)]) (.face "plate.top"), .untold),
  ("a top with a hole less", face (holed [(10, 10)]) plate (.face "plate.top"), .untold),
  ("a ball, and a hollow with its shape", face (feature (name := "a") do return ball (vec 0 0 0) 5)
    (feature (name := "c") do return block (vec (-9) (-9) (-9)) (vec 9 9 9) \ ball (vec 0 0 0) 5) (.face "a.wall"), .lost),
  ("all edges of a face, and then a hole", edge plate (holed [(10, 10)]) (.around "plate.top" 4), .lost),
  ("all edges of a face of a step with another name", edge plate (plate "slab") (.around "plate.top" 4), .now "4 around slab.top"),
  ("two edges between two faces, with another name", edge (slotted) (slotted "slab") (.edge "plate.top" "plate.front" (count := 2)),
    .now "slab.top | slab.front of 2"),
  ("the first of three holes deleted, a pick of the second",
    face (holed [(10, 10), (30, 10), (50, 10)]) (holed [(30, 10), (50, 10)]) (.face "hole1.2.wall"), .moved "hole1.1.wall"),
  ("the same, its edge", edge (holed [(10, 10), (30, 10), (50, 10)]) (holed [(30, 10), (50, 10)]) (.edge "hole1.2.wall" "plate.top"),
    .moved "plate.top | hole1.1.wall"),
  ("the last of three holes deleted", face (holed [(10, 10), (30, 10), (50, 10)]) (holed [(10, 10), (30, 10)]) (.face "hole1.2.wall"), .stays),
  ("a row of holes from the other end",
    face (row (holed [(10, 10)]) 1 4) (row (holed [(40, 10)]) (-1) 4) (.face "row1.2.1.wall"), .moved "row1.3.1.wall"),
  ("a row of holes without one", face (row (holed [(10, 10)]) 1 4) (row (holed [(10, 10)]) 1 4 ["2"]) (.face "row1.3.1.wall"), .stays),
  ("another predicate behind a name", face (seated (vec 0 0 1) 2) (seated (vec 1 0 0) 4) (.face "b.seat"), .moved "b.top"),
  ("another predicate and another size at once", face (seated (vec 0 0 1) 2) (seated (vec 1 0 0) 4 3) (.face "b.seat"), .untold),
  ("a cone", face (cones "a") (cones "c") (.face "a.wall"), .now "c.wall"),
  ("the edge of a cone", edge (cones "a") (cones "c") (.edge "a.wall" "a.top"), .now "c.wall | c.top"),
  ("a longer cone", face (cones "a") (cones "c" 6) (.face "a.wall"), .lost),
  ("a whole ring", face (ring "a") (ring "c") (.face "a.wall"), .now "c.wall"),
  ("a thicker ring", face (ring "a") (ring "c" 3) (.face "a.wall"), .lost),
  ("the groove of a ring", face (grooved "a") (grooved "c") (.face "a.piece2.wall"), .now "c.piece2.wall"),
  ("a ball with a flat", face (flat "a") (flat "c") (.face "a.wall"), .now "c.wall"),
  ("a ball with another flat", face (flat "a") (flat "c" 4) (.face "a.wall"), .lost),
  ("the wall of a hole, and a rod in its place", face tube rod (.face "p.wall.wall"), .lost),
  ("a rod, and the wall of a hole in its place", face rod tube (.face "p.wall"), .untold),
  ("the rim of a hole, and that of a rod in its place", edge tube rod (.edge "p.wall.wall" "p.top"), .lost),
  ("the round edge of half a rod", edge (halfRod "a" true true) (halfRod "c" true true) (.edge "a.wall" "a.top"), .now "c.wall | c.top"),
  ("the same with its axis drawn the other way", edge (halfRod "a" true true) (halfRod "c" true false) (.edge "a.wall" "a.top"),
    .now "c.wall | c.top"),
  ("the other arc of the same circle", edge (halfRod "a" true true) (halfRod "c" false true) (.edge "a.wall" "a.top"), .lost),
  ("the wall of the other half", face (halfRod "a" true true) (halfRod "c" false true) (.face "a.wall"), .lost),
  ("a body of two, cut by a feature with another name", face (half "split1" 4 0) (half "split2" 4 0) (.face "split1.top"), .now "split2.top"),
  ("a body of two, a face that the cut left whole", face (half "split1" 4 0) (half "split2" 5 0) (.face "cube.bottom"), .stays),
  ("a body of two, a face that the cut made shorter", face (half "split1" 4 0) (half "split1" 5 0) (.face "cube.left"), .untold)]

/-- Whether nothing is found in a boundary that is only approximate, not even the same one again. -/
def blind : Bool := match plate.bind Brep.make with
  | .ok b =>
    let c := { b with exactness := .approximate }
    (b.facesAgain b [0]).isOk && !(b.facesAgain c [0]).isOk && !(c.facesAgain b [0]).isOk && !(c.edgesAgain c [0]).isOk &&
      (b.facesLeft b [0] [1]).length = 1 && (c.facesLeft c [0] [1]).isEmpty
  | .error _ => false

/-- The inside of the cubic with the radius `(t + 2)(t + 1)(t - 3)` at the height `t²`, turned about its axis, below a lid at the height 16. -/
def cubic : Solid := .prim [(.lathe (vec 0 0 0) (vec 0 0 1) (-6, 0) (0, 1) (1, 0) (-7), false), (.plane (vec 0 0 1) 16, false)] none

/-- The same without the closed lobe at its foot. -/
def horned : Solid := .inter cubic (.prim [(.plane (vec 0 0 (-1)) (-6), false)] none)

/-- Whether two faces that do not touch, on one side of one surface, are refused for two. One has a rim and the other is a closed lobe. By
their sides and edges alone they are the same (`Brep.sameFace`), and one of them is not taken for the other either where only one is left. -/
def twice : Bool := match Brep.make cubic, Brep.make horned with
  | .ok b, .ok c => b.faceSides == [(0, true), (1, true), (0, true)] && c.faceSides == [(0, true), (1, true)] &&
      Brep.places (b.sameFace b (0, true)) b.faceSides == [0, 2] && Brep.places (b.sharesStrip b (0, true)) b.faceSides == [0, 2] &&
      [b.facesAgain b [0], b.facesKept b [0], b.facesAgain b [2], b.facesAgain c [0], b.facesAgain c [2], b.facesKept c [2],
        c.facesAgain b [0], c.facesKept b [0]].all (!·.isOk) &&
      (b.facesAgain b [1]).toOption == some [1] && (b.edgesAgain b [0]).toOption == some [0] && (c.facesAgain c [0]).toOption == some [0]
  | _, _ => false

/-- Runs the tests and says how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, got, want) in checks do
    if got != want then
      failed := failed + 1
      say s!"FAILED found again: {name}: {reprStr got}, and not {reprStr want}"
  if !blind then
    failed := failed + 1
    say "FAILED found again: an approximate boundary"
  if !twice then
    failed := failed + 1
    say "FAILED found again: a face that is listed twice"
  say s!"{checks.length + 2} checks of faces and edges found again"
  return failed

end FoundAgainTests
