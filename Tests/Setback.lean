import LeanKernel.Copies
import LeanKernel.Cutting
import LeanKernel.Setback
import LeanKernel.Outlined
import LeanKernel.Parting

/-!
# Faces of ordinary parts and of split ones set back

In this file we set chosen faces of blocks, rods, cones and parts with pockets, holes and bosses back, and compare the volume with a
formula. The faces of the pieces of a turning cube of 27 are set back as a whole, and their volumes are compared with those that Open CASCADE
finds for the same pieces drawn with the moved profile.

## Tags

set back, clearance, gap, name, test
-/

open LeanKernel Solid

namespace SetbackTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)

/-- The solid of `s`, named as the feature `f`. -/
def of (f : String) (s : Solid) : Res Solid := feature (return s) f

def base : Res Solid := of "base" (block (vec 0 0 0) (vec 10 6 4))
def pocket : Res Solid := do return (← base) \ (← of "p" (block (vec 2 2 2) (vec 5 4 4)))
def hole : Res Solid := do return (← base) \ (← of "h" (cylinder (vec 5 3 (-1)) (vec 5 3 5) 1))
def boss : Res Solid := do return (← base) ∪ (← of "b" (cylinder (vec 5 3 4) (vec 5 3 7) 2))
def stem : Res Solid := do return (← base) ∪ (← of "b" (block (vec 2 2 4) (vec 5 4 7)))
def rod : Res Solid := of "r" (cylinder (vec 0 0 0) (vec 0 0 6) 2)
def angle : Res Solid := feature (name := "l") do return extruded [(0, 0), (6, 0), (6, 2), (2, 2), (2, 6), (0, 6)] 0 3
def frustum : Res Solid := feature (name := "k") do return revolved [(0, 0), (4, 0), (1, 4), (0, 4)]
def dome : Res Solid := do return (← of "s" (ball (vec 0 0 0) 5)) ∩ (← of "c" (halfSpace (vec 0 0 (-1)) 0))

def back (s : Res Solid) (faces : List String) (t : Surd) (madeBy : List String := []) : Res Solid :=
  feature (name := "back") do (← s).setbackOn (faces.map (.face ·)) t madeBy

/-- A block with one round edge, and one with three that meet at a corner. -/
def round1 : Res Solid := feature (name := "round") do (← base).filletedOn [.edge "base.top" "base.right"] 1
def round3 : Res Solid := feature (name := "round") do
  (← base).filletedOn [.edge "base.top" "base.right", .edge "base.top" "base.back", .edge "base.right" "base.back"] 1

/-- What is set back, and the volume that is left, by hand. -/
def volumes : List (String × Res Solid × String) := [
  ("a round edge with all faces", back round1 [] (q 1 2) ["base", "round"], "535/4 + 5/16·π"),
  ("a round edge with all faces, out", back round1 [] (q (-1) 2) ["base", "round"], "1477/4 + 63/16·π"),
  ("three round edges that meet at a corner", back round3 [] (q 1 2) ["base", "round"], "131 + 95/96·π"),
  ("a round edge with the two faces beside it", back round1 ["base.top", "base.right"] (q 1 2) ["round"], "198 + 3/8·π"),
  ("the top of a block", back base ["base.top"] 1, "180"),
  ("the top of a block, out", back base ["base.top"] (-1), "300"),
  ("every face of a block", back base [] 1 ["base"], "64"),
  ("the floor of a pocket", back pocket ["p.bottom"] 1, "222"),
  ("all of a pocket", back pocket [] (q 1 2) ["p"], "210"),
  ("all of a pocket, by its name alone", feature (name := "back") do (← pocket).setback ["p"] (q 1 2), "210"),
  ("all of a pocket, out", back pocket [] (q (-1) 2) ["p"], "237"),
  ("the face that a pocket is in", back pocket ["base.top"] 1, "174"),
  ("the face that a pocket is in, out", back pocket ["base.top"] (-1), "282"),
  ("the wall of a hole", back hole ["h.wall"] (q 1 2), "240 - 9·π"),
  ("the wall of a hole, out", back hole ["h.wall"] (q (-1) 2), "240 - π"),
  ("the face that a boss stands on", back boss ["base.top"] 1, "180 + 16·π"),
  ("the face that a boss stands on, out", back boss ["base.top"] (-1), "300 + 8·π"),
  ("the wall of a boss", back boss ["b.wall"] (q 1 2), "240 + 27/4·π"),
  ("the wall of a boss, out", back boss ["b.wall"] (q (-1) 2), "240 + 75/4·π"),
  ("the face that a block stands on", back stem ["base.top"] 1, "204"),
  ("a side of a block that stands on another", back stem ["b.right"] (-1), "264"),
  ("the wall of a rod", back rod ["r.wall"] 1, "6·π"),
  ("the end of a rod", back rod ["r.top"] 1, "20·π"),
  -- Its legs are 2 wide, and become 1 wide, over a height of 2: 5 + 4 squares of 1.
  ("every face of an angle", back angle [] (q 1 2) ["l"], "18"),
  -- The slope goes 3 in for 4 up, so 1/4 of material is 5/16 less of radius at each height, and the ends are 1/4 nearer: from 7/2 to 7/8.
  ("every face of a frustum", back frustum [] (q 1 4) ["k"], "2401/128·π"),
  ("the flat of half a ball", back dome ["c.bottom"] 1, "176/3·π"),
  ("the round of half a ball", back dome ["s.wall"] 1, "128/3·π")]

/-- What is refused, and words of the refusal. -/
def refusals : List (String × Res Solid × List String) := [
  ("a block of no height", back base ["base.top"] 4, ["fits"]),
  ("both ends of a block", back base ["base.top", "base.bottom"] 2, ["fits"]),
  ("the floor of a pocket out of the part", back pocket ["p.bottom"] 2, ["fits"]),
  ("a hole closed", back hole ["h.wall"] (-1), ["nothing would be left of the face h.wall", "fits"]),
  ("a hole wider than the part", back hole ["h.wall"] 5, ["fits"]),
  ("a boss drowned", back boss ["base.top"] (-4), ["fits"]),
  ("nothing", back base ["base.top"] 0, ["nothing moves"]),
  ("no face", back base [] 1, ["no face is picked"]),
  ("no such feature", back base [] 1 ["cut"], ["no face was made by cut"]),
  ("a feature that made no face", feature (name := "back") do (← pocket).setback ["p", "cut"] 1, ["no face of the part was made by cut"]),
  ("into a round", back (feature (name := "round") do (← base).filletedOn [.edge "base.top" "base.right"] 1) ["base.top"] (q 1 2),
    ["before the round is made"])]

/-! ### The pieces of a turning cube -/

def sides : List (String × P3) :=
  [("right", vec 1 0 0), ("back", vec 0 1 0), ("top", vec 0 0 1), ("left", vec (-1) 0 0), ("front", vec 0 (-1) 0)]

/-- The round cone about the axis `a` with its tip at the height `t`, which goes `r` out for each `h` up. -/
def coneOn (a : P3) (t r h : Surd) : Res Solid :=
  (Cutter.revolved (0, t) [.to (40 * r, t + 40 * h), .to (0, t + 40 * h), .to (0, t)] (a := a) (names := ["side", "far", "axis"])).solidFor none

/-- A layer that turns about the axis `a`: what is above a flat, or in a ball and above a cone; without what lies in a smaller ball and not above a
steeper cone. Each of its five sides is written once. The first cone goes `r` out for each `h` up. -/
def layer (r h : Surd) (n : String) (a : P3) : Res Solid := do
  return ((← of (n ++ "Flat") (cylinder (a.smul (q 19 2)) (a.smul 40) 60)) ∪
      ((← of (n ++ "Ball") (ball (vec 0 0 0) (q 193 10))) ∩ (← feature (name := n ++ "Cone") (coneOn a 0 r h)))) \
    ((← of (n ++ "Core") (ball (vec 0 0 0) 15)) \ (← feature (name := n ++ "Tip") (coneOn a 2 21 62)))

/-- The piece of the cube inside some layers and outside others. -/
def piece (r h : Surd) (inside outside : List String) : Res Solid := do
  let named := fun (l : List String) => sides.filter fun (n, _) => l.contains n
  let cube ← of "cube" (block (vec (q (-57) 2) (q (-57) 2) (q (-57) 2)) (vec (q 57 2) (q 57 2) (q 57 2)))
  let s ← (named inside).foldlM (fun s (n, a) => return s ∩ (← layer r h n a)) cube
  (named outside).foldlM (fun s (n, a) => return s \ (← layer r h n a)) s

/-- The pieces, with the volume before and after 1/10 comes off every face that a layer made, by Open CASCADE. -/
def pieces : List (String × (Surd × Surd) × List String × List String × String × String) := [
  ("a corner", (176, 57), ["right", "back", "top"], [], "7366.4313", "7220.4961"),
  ("an edge", (176, 57), ["back", "top"], ["right", "left"], "7133.6271", "6966.3772"),
  ("a centre", (176, 57), ["top"], ["right", "back", "left", "front"], "4665.9410", "4507.8535"),
  ("a corner, first cone at 69.4°", (117, 44), ["right", "back", "top"], [], "7223.1177", "7086.4143"),
  ("an edge, first cone at 69.4°", (117, 44), ["back", "top"], ["right", "left"], "7149.4046", "6984.7829"),
  ("a centre, first cone at 69.4°", (117, 44), ["top"], ["right", "back", "left", "front"], "4825.4709", "4666.4453")]

def made (l : List String) : List String := l.flatMap fun n => ["Flat", "Ball", "Cone", "Core", "Tip"].map (n ++ ·)

def exact (s : Res Solid) : Res Report := do
  let r ← (← Brep.make (← s)).measure
  if r.exactness != .exact then refuse .undecided "its volume is not exact"
  return r

/-- Two bodies side by side, set back from each other. -/
def halves : Res Bodies := feature (name := "gap") do
  let cut := feature (name := "cut") do (← base).split (Cutter.plane (vec 4 0 0) (vec 1 0 0)) (name := "cut")
  (← cut).setback ["cut"] (q 1 10)

/-- The two halves and their mirror images. -/
def mirrored : Res Bodies := feature (name := "mir") do
  let cut := feature (name := "cut") do (← base).split (Cutter.plane (vec 4 0 0) (vec 1 0 0)) (name := "cut")
  (← cut).mirrored ⟨vec (-1) 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩ (name := "mir")

/-- The block with a hole through it, made by the feature `f`, split in one feature by two flats, the ways `up` and `right`. -/
def quarters (f : String) : Res Bodies := feature (name := "cuts") do
  let s := (← base) \ (← of f (cylinder (vec 5 3 (-1)) (vec 5 3 5) 1))
  s.splitEach [("up", Cutter.plane (vec 0 0 2) (vec 0 0 1)), ("right", Cutter.plane (vec 5 0 0) (vec 1 0 0))] (name := "cuts")

/-- A block with a hole that the feature `2` made, and its mirror image as a body of its own. -/
def numbered : Res Bodies := feature (name := "mir") do
  let s := (← base) \ (← of "2" (cylinder (vec 5 3 (-1)) (vec 5 3 5) 1))
  s.mirroredApart ⟨vec (-1) 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩ (name := "mir")

/-- Two bosses of two features on one block, 2 and 3 high. -/
def bosses : Res Solid := do
  return (← base) ∪ (← of "b1" (block (vec 1 1 4) (vec 3 3 6))) ∪ (← of "b2" (block (vec 5 1 4) (vec 7 3 7)))

/-- An outline with a re-entrant corner. -/
def notched : Res Solid := feature (name := "v") do return extruded [(0, 0), (8, 0), (8, 6), (4, 3), (0, 6)] 0 2

/-- The names of the faces of a part. -/
def namesOf (s : Res Solid) : Res (List (List String)) := do
  let s ← s
  let b ← Brep.make s
  return ((b.faceNaming s (b.edgeNaming s)).map fun n => n.sure.mergeSort (· ≤ ·)).mergeSort fun l m => toString l ≤ toString m

/-- What has to be so of names and of several bodies, each with whether it is. -/
def claims : List (String × Res Bool) :=
  let volumes := fun (b : Bodies) => b.list.map fun x => (x.measures.get.toOption.map (toString ·.volume)).getD "none"
  let first := back notched ["v.side3", "v.side4"] (q 1 2)
  [("copies move with what they were copied from", do
      return volumes (← (← mirrored).setback ["cut"] (q 1 10)) == ["708/5", "708/5", "468/5", "468/5"]),
    ("the faces that will move are counted", do
      let l ← (← mirrored).facesMadeBy ["cut"]
      return l.length == 4 && l.all (·.2 == 1)),
    ("faces keep their names where the sides of parts lie inside", do return (← namesOf first) == (← namesOf notched)),
    ("so all of them move the next time", do return (toString (← exact (back first [] (q 1 4) ["v"])).volume) == "4635/128"),
    ("a feature with the name of a way of a later split moves alone", do
      return volumes (← (← quarters "up").setback ["up"] (q (-1) 4)) == List.replicate 4 "60 - 9/16·π"),
    ("the ways move with their feature", do
      let l ← (← quarters "up").facesMadeBy ["cuts"]
      return l.length == 4 && l.all (·.2 == 2)),
    ("a feature with the name of a number of a copy moves alone", do
      let b ← numbered
      return (← b.facesMadeBy ["2"]).map (·.2) == [1, 1] && (← b.facesMadeBy ["mir"]).map (·.2) == [0, 7] &&
        volumes (← b.setback ["2"] (q (-1) 2)) == ["240 - π", "240 - π"]),
    ("which names are of a feature", do
      let yes := [("mir.2.cut.plane", "cut"), ("mir.2.cut.plane", "mir"), ("mir.2.grid.3-2.cut.plane", "cut"), ("cuts.up.plane", "cuts"),
        ("grid.3.wall", "grid")]
      let no := [("mir.2.cut.plane", "2"), ("cuts.up.plane", "up"), ("f.bolt.top", "bolt"), ("mir.2.f.bolt.top", "bolt"),
        ("cut.plane", "plane"), ("split10.plane", "split1"), ("grid.3.wall", "wall"), ("top", "top")]
      return yes.all (fun (t, f) => isMadeBy t f) && !no.any fun (t, f) => isMadeBy t f),
    ("a boss raised to the level of another has one face with it", do
      let s := back bosses ["b1.top"] (-1)
      return toString (← exact s).volume == "264" && (← namesOf s).contains ["b1.top", "b2.top"]),
    ("a negative amount", do return volumes (← (← halves).setback ["cut"] (q (-2) 10)) == ["732/5", "492/5"])]

/-- Runs the tests and gives how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (what, s, v) in volumes do
    match exact s with
    | .ok r => unless toString r.volume == v do failed := failed + 1; say s!"FAIL {what}: {r.volume}, not {v}"
    | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
  for (what, s, words) in refusals do
    match s with
    | .ok _ => failed := failed + 1; say s!"FAIL {what}: not refused"
    | .error e =>
      unless words.all fun w => (e.why.splitOn w).length > 1 do failed := failed + 1; say s!"FAIL {what}: {e.why}"
      -- The size it names can be made.
      if words.contains "fits" then
        if let some (.number x) := e.operands.getLast? then
          unless (match what with
            | "a block of no height" => (back base ["base.top"] x).toOption.isSome && !x.lt 3
            | "a hole closed" => (back hole ["h.wall"] x).toOption.isSome && x.sign < 0
            | _ => true) do failed := failed + 1; say s!"FAIL {what}: the size {x} does not fit, or is too careful"
  for (what, (r, h), inside, outside, v, w) in pieces do
    let s := piece r h inside outside
    for (s, v) in [(s, v), (back s [] (q 1 10) (made (inside ++ outside)), w)] do
      match exact s with
      | .ok r => unless r.volume.decimal? 4 == some v do failed := failed + 1; say s!"FAIL {what}: {r.volume.decimal? 4}, not {v}"
      | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
  -- The gap: 1/10 off either side, and nothing off the outside. The names of the bodies and of the faces are the old ones.
  match halves with
  | .error e => failed := failed + 1; say s!"FAIL two halves: {e.why}"
  | .ok b =>
    let l := b.list.map fun x => (x.name, (x.measures.get.toOption.map (toString ·.volume)))
    unless l == [("cut.inside", some "708/5"), ("cut.outside", some "468/5")] do failed := failed + 1; say s!"FAIL two halves: {l}"
    let eased := do (← b.on "cut.inside" fun s => s.filletedOn [.edge "cut.plane" "base.top"] (q 1 2)).body "cut.inside"
    if let .error e := eased.bind Brep.make then failed := failed + 1; say s!"FAIL a round after it: {e.why}"
  for (what, r) in claims do
    match r with
    | .ok true => pure ()
    | .ok false => failed := failed + 1; say s!"FAIL {what}"
    | .error e => failed := failed + 1; say s!"FAIL {what}: {e.why}"
  say s!"set back: {failed} failed"
  return failed

end SetbackTests
