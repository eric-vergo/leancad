import Examples.Features.MirroredBracket
import LeanKernel.Bounds
import LeanKernel.Copies

/-!
# Tests of mirrored parts and of patterns of copies

In this file we test ordinary parts with copies in them: their volumes against closed forms worked out by hand from the
sizes, and against the bounds found from the recipe alone (`Solid.volumeBetween`), the names and numbers of the copies, and what
is refused.

## Tags

mirror, pattern, copy, name, test
-/

open LeanKernel Solid

namespace CopyTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)

def yz : FaceFrame := ⟨vec 0 0 0, vec 0 1 0, vec 0 0 1, vec 1 0 0⟩
def xz : FaceFrame := ⟨vec 0 0 0, vec 1 0 0, vec 0 0 1, vec 0 (-1) 0⟩

/-- `a + b π`. -/
def withPi (a : Surd) (b : Surd := 0) : Val := Val.ofSurd a + Val.ofSurd b * Val.pi

/-! ### Ordinary parts -/

def disc : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 1) 10 \ cylinder (vec 0 0 (-1)) (vec 0 0 2) 4
def bolt : Res Solid := feature do return cylinder (vec 7 0 (-1)) (vec 7 0 2) 1
def flange : Res Solid := feature do (← disc).cutAround (← bolt) .z 8

def plate : Res Solid := feature do return block (vec 0 0 0) (vec 24 16 1)
def drill : Res Solid := feature do return cylinder (vec 3 2 (-1)) (vec 3 2 2) 1
def grid : Res Solid := feature do (← plate).cutAlong (← drill) (vec 1 0 0) 4 5 (vec 0 1 0) 4 4
def gridLess : Res Solid := feature do
  (← plate).cutAlong (← drill) (vec 1 0 0) 4 5 (vec 0 1 0) 4 4 (without := ["2-2", "3-2", "5"])

def arm : Res Solid := feature do return block (vec 0 0 0) (vec 6 4 1) ∪ block (vec 5 0 0) (vec 6 4 5)
def armBored : Res Solid := feature do return (← arm) \ cylinder (vec 3 2 (-1)) (vec 3 2 2) 1
def bracket : Res Solid := feature do (← armBored).mirrored yz

def hub : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 2) 2
def rim : Res Solid := feature do
  return (← hub) ∪ (cylinder (vec 0 0 0) (vec 0 0 2) 10 \ cylinder (vec 0 0 (-1)) (vec 0 0 3) 9)
def spoke : Res Solid := feature do return block (vec 1 (q (-1) 2) (q 1 2)) (vec (q 19 2) (q 1 2) (q 3 2))
def wheel : Res Solid := feature do (← rim).joinAround (← spoke) .z 6

def sink : Res Solid := feature do
  (← feature (name := "foot") do return block (vec 0 0 0) (vec 20 8 1)).joinAlong (block (vec 1 0 1) (vec 2 8 5)) (vec 1 0 0) 3 6

def link : Res Solid := feature do return block (vec 0 0 0) (vec 6 2 1) \ cylinder (vec 3 1 (-1)) (vec 3 1 2) (q 1 2)
/-- Three of them, each over the last unit of the one before. -/
def chain : Res Solid := feature do (← link).copiedAlong (vec 1 0 0) 5 3

def blade : Res Solid := feature do return block (vec (-6) (-1) 0) (vec 6 1 1)
/-- Three bars across each other in one middle, a star of 6 points. -/
def star : Res Solid := feature do (← blade).copiedAround .z 3 60

def ear : Res Solid := feature do
  return (block (vec 0 (-3) 0) (vec 8 3 1) ∪ cylinder (vec 8 0 0) (vec 8 0 1) 3) \ cylinder (vec 8 0 (-1)) (vec 8 0 2) 1
def yoke : Res Solid := feature do return (← hub) ∪ (← (← ear).mirrored yz)

def shaft : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 10) 5
def groove : Res Solid := feature do return ring (vec 0 0 2) (vec 0 0 1) 5 1
def grooved : Res Solid := feature do (← shaft).cutAlong (← groove) (vec 0 0 1) 3 3

/-- A name, a part and its volume, worked out by hand. -/
def parts : List (String × Res Solid × Val) := [
  -- A disc of radius 10 less its bore of radius 4 and eight holes.
  ("a flange with a bolt circle of eight", flange, withPi 0 (100 - 16 - 8)),
  ("a plate with a grid of 5 by 4 holes", grid, withPi (24 * 16) (-20)),
  ("the same with three holes left out", gridLess, withPi (24 * 16) (-17)),
  -- Each half is 24 and 16 above it, less a hole.
  ("a bracket mirrored at the face it stands on", bracket, withPi 80 (-2)),
  ("a heat sink with six fins", sink, withPi (160 + 6 * 32)),
  ("three links that overlap by a unit", chain, withPi (32) (-(q 3 4))),
  -- Three bars of 24. Their three common parts, two by two, are rhombi of area `4 / sin 60°`, and the common part of all three is a
  -- hexagon of width 2, of area `2 √3`.
  ("three bars across each other", star, withPi (72 - 3 * (8 / root 3) + 2 * root 3)),
  -- In the layer of the ears, 96 with a half disc of radius 3 at each end and two holes, the hub of radius 2 is inside them. It is 1 more.
  ("a yoke of two ears on a hub", yoke, withPi 96 (9 - 2 + 4)),
  ("the bracket of the example", Examples.Features.MirroredBracket.whole, withPi (2 * (96 + 42)) (-6)),
  ("the flange of the example, with a hole left out", Examples.Features.MirroredBracket.flange, withPi 0 (100 - 16 - 7)),
  -- By Pappus each groove takes the half disc of area `π / 2`, whose centroid is `4 / (3 π)` in from the wall, on its way round.
  ("a shaft with three round grooves", grooved, withPi 0 254 - Val.ofSurd 15 * (Val.pi * Val.pi))]

def reportOf (s : Res Solid) : Res Report := do (← s).report

/-- What is wrong with a part, of the volume `v`. Its bounds leave no more than $2^{-n}$ of its box undecided, for `n = fine`. -/
def faults (name : String) (s : Res Solid) (v : Val) (fine : Nat := 12) : List String :=
  match s, reportOf s with
  | .ok t, .ok r =>
    let (x, w) := (r.volume.enclose, v.enclose)
    (if (r.volume - v).sign? == some 0 then [] else [s!"{name}: the volume is {r.volume}, not {v}"]) ++
    (match t.volumeBetween fine with
      | some (lo, hi) => if lo ≤ x.hi && x.lo ≤ hi && lo ≤ w.hi && w.lo ≤ hi then [] else [s!"{name}: outside its bounds"]
      | none => [s!"{name}: no bounds"])
  | .error e, _ | _, .error e => [s!"{name}: {e}"]

/-! ### Touching, overlapping and aslant copies -/

/-- The part `s` as one of the feature `x`. -/
def of (s : Res Solid) : Res Solid := feature s "x"

def bar : Solid := block (vec 0 0 0) (vec 24 16 1)
def hole (x y : Surd) : Solid := cylinder (vec x y (-1)) (vec x y 2) 1

/-- Copies that touch in a point, along a line or on a face, that overlap, that lie one on the other or that reach over the edge. -/
def odd : List (String × Res Solid × Val) := [
  ("holes that touch", of (bar.cutAlong (hole 3 8) (vec 1 0 0) 2 4 (name := "x")), withPi 384 (-4)),
  -- Two circles of radius 1 with the centres 1 apart share `2 π / 3 - √3 / 2`. The first and the third touch.
  ("holes that overlap", of (bar.cutAlong (hole 3 8) (vec 1 0 0) 1 4 (name := "x")), withPi (384 - q 3 2 * root 3) (-2)),
  ("holes at both ends, half over the edge", of (bar.cutAlong (hole 0 8) (vec 1 0 0) 12 3 (name := "x")), withPi 384 (-2)),
  ("slots that share a face", of (bar.cutAlong (block (vec 3 2 (-1)) (vec 5 4 2)) (vec 1 0 0) 2 3 (name := "x")), withPi 372),
  ("slots that touch along an edge",
    of (bar.cutAlong (block (vec 3 2 (-1)) (vec 5 4 2)) (vec 1 1 0) (2 * root 2) 3 (name := "x")), withPi 372),
  ("stairs that touch along an edge", of ((block (vec 0 0 0) (vec 3 4 1)).copiedAlong (vec 3 0 1) (root 10) 4 (name := "x")),
    withPi 48),
  ("stairs that overlap", of ((block (vec 0 0 0) (vec 3 4 2)).copiedAlong (vec 2 0 1) (root 5) 3 (name := "x")), withPi 64),
  ("a bar turned onto itself", of (do (← blade).copiedAround .z 2 (name := "x")), withPi 24),
  ("a bar mirrored onto itself", of (do (← blade).mirrored yz (name := "x")), withPi 24),
  ("a cylinder turned about its own axis", of (do (← hub).copiedAround .z 5 (name := "x")), withPi 0 8),
  ("balls that touch", of ((ball (vec 0 0 0) 1).copiedAlong (vec 1 0 0) 2 3 (name := "x")), withPi 0 4),
  ("balls that overlap", of ((ball (vec 0 0 0) 1).copiedAlong (vec 1 0 0) 1 3 (name := "x")), withPi 0 (4 - q 5 6)),
  ("eight wedges that make up a disc", of (((cylinder (vec 0 0 0) (vec 0 0 1) 2).sectorBy (.ofDegrees 45)).copiedAround .z 8
    (name := "x")), withPi 0 4),
  ("an ear and its mirror image that touch a hub along a line",
    of (do return (← hub) ∪ (← (block (vec 2 (-3) 0) (vec 8 3 1)).mirrored yz (name := "x"))), withPi 72 8),
  ("two crossed tubes", of ((cylinder (vec (-5) 0 0) (vec 5 0 0) 1).copiedAround .z 2 90 (name := "x")), withPi (-(q 16 3)) 20),
  -- Each two of them share `(16 / 3) / sin 60°`, and all three `8 / √3`.
  ("three tubes at 60 degrees", of ((cylinder (vec (-5) 0 0) (vec 5 0 0) 1).copiedAround .z 3 60 (name := "x")),
    withPi (-8 * root 3) 30),
  ("a mirror at an aslant plane through an edge", of (do
    (← armBored).mirrored ⟨vec 6 0 0, vec 0 1 0, vec 1 0 1, vec 1 0 (-1)⟩ (name := "x")), withPi 80 (-2)),
  ("blocks about an aslant axis", of ((block (vec 3 0 0) (vec 5 1 1)).copiedAround ⟨vec 0 0 0, vec 1 1 1⟩ 3 (name := "x")), withPi 6)]

/-! ### Names, numbers, marks and refusals -/

/-- The names of the faces of `s`, each once. -/
def names (s : Res Solid) : List String :=
  ((do let s ← s; return ((← Brep.make s).faceNames s).flatten.eraseDups) : Res (List String)).toOption.getD []

/-- Whether `s` is refused, by the feature `f`, for a reason with `why` in it. -/
def refusedBy {α : Type} (s : Res α) (f why : String) : Bool := match s with
  | .ok _ => false
  | .error e => e.kind == .invalid && e.feature == some f && (toString e |>.splitOn why).length > 1

/-- The frame that each number of a pattern has. -/
def frames (p : Pattern) : List (String × String) :=
  (p.copies.toOption.getD []).map fun c => (c.number, reprStr (c.o, c.i, c.j, c.k))

def markOf (s : Res Solid) : Option Exactness := (reportOf s).toOption.map (·.exactness)

/-- The names, volumes and marks of the bodies of `b`. -/
def bodies (b : Res Bodies) : Option (List (String × String × Exactness)) := do
  (← b.toOption).list.mapM fun x => do
    let r ← x.measures.get.toOption
    return (x.name, toString r.volume, r.exactness)

def cube : Res Solid := feature do return block (vec 1 0 0) (vec 3 2 2)
def row : Res Bodies := feature do (← cube).apartAlong (vec 1 0 0) 4 3
def touching : Res Bodies := feature do (← cube).apartAlong (vec 1 0 0) 2 3
def close : Res Bodies := feature do (← cube).apartAlong (vec 1 0 0) (q 3 2) 3
def twins : Res Bodies := feature do (← cube).mirroredApart yz
def raised : Res Bodies := feature do (← twins).copiedAlong (vec 0 0 1) 5 2 (only := ["twins.2"])
def turned : Res Bodies := feature do (← twins).mirrored xz (only := ["twins.1"]) (keep := false)
def ringed : Res Bodies := feature do (block (vec 5 0 0) (vec 7 2 2)).apartAround .z 7
def wedges : Res Bodies := feature do
  ((cylinder (vec 0 0 0) (vec 0 0 1) 2).sectorBy (.ofDegrees (360 / 7))).apartAround .z 7
def rings : Res Bodies := feature do (ring (vec 0 0 0) (vec 0 0 1) 5 1).apartAlong (vec 1 0 0) 11 2
/-- Two links of a chain: each goes through the middle of the other. -/
def links : Res Bodies := feature do (ring (vec 0 0 0) (vec 0 0 1) 5 1).apartAround ⟨vec (q 5 2) 0 0, vec 0 1 1⟩ 2
def tiled : Res Bodies := feature do
  ((cylinder (vec 0 0 0) (vec 0 0 1) 2).sectorBy (.ofDegrees 45)).apartAround .z 8

def checks : List (String × (Unit → Bool)) := [
  ("each hole has its number", fun _ =>
    (names flange).filter (·.startsWith "flange") == (List.range 8).map (s!"flange.{· + 1}.wall") ||
      (((List.range 8).map (s!"flange.{· + 1}.wall")).all (names flange).contains &&
        ((names flange).filter (·.startsWith "flange")).length == 8)),
  ("holes in rows have the numbers of both directions, and those left out are missing", fun _ =>
    let l := names gridLess
    ["1", "2", "4", "1-2", "4-2", "5-2", "3-4", "5-4"].all (l.contains s!"gridLess.{·}.wall") &&
      !["2-2", "3-2", "5"].any (l.contains s!"gridLess.{·}.wall")),
  ("a tool of several features keeps their names behind the number", fun _ =>
    let l := names (do
      let deep ← feature (do return (← drill) ∪ cylinder (vec 3 2 (q 1 2)) (vec 3 2 2) 2) "sunk"
      of (bar.cutAlong deep (vec 1 0 0) 6 2 (name := "x")))
    ["x.1.drill.wall", "x.2.drill.wall", "x.1.sunk.wall", "x.2.sunk.wall"].all l.contains),
  ("a part keeps its names, and those of its mirror image have the feature and the number before them", fun _ =>
    let l := names bracket
    ["arm.top", "armBored.wall", "bracket.2.arm.top", "bracket.2.armBored.wall"].all l.contains &&
      (names Examples.Features.MirroredBracket.whole).contains "whole.2.holes.2.wall"),
  ("the mirror image alone keeps the names", fun _ =>
    names (feature (do (← armBored).mirrored yz (keep := false) (name := "x")) "x") |>.all (names armBored).contains),
  ("a copy keeps its number and its place when more are added", fun _ =>
    let along := fun (m n : Nat) => Pattern.along (vec 1 2 0) 3 m (vec 0 0 1) 2 n
    (frames (along 3 2)).length == 6 && (frames (along 3 2)).all (frames (along 5 4)).contains &&
      (frames (.around .z 3 30)).all (frames (.around .z 9 30)).contains),
  ("a pick on the third hole stays on it when there are more", fun _ =>
    [4, 5].all fun (n : Nat) => (reportOf (do
      let s ← feature (do (← plate).cutAlong (← drill) (vec 1 0 0) 4 n (name := "holes")) "holes"
      s.chamferedOn [.edge "holes.3.wall" "plate.top"] (.two (q 1 4) (q 1 4)))).toOption.any fun r =>
        -- The chamfer takes a triangle of area `1 / 32`, whose centroid is `1 + 1 / 12` from the axis, on its way round.
        (r.volume - withPi 384 (-(.ofRat n) - q 13 192)).sign? == some 0),
  ("an angle that square roots do not give is rounded, and marked", fun _ =>
    markOf (do (← disc).cutAround (← bolt) .z 7 (name := "x")) == some .rounded && markOf flange == some .exact &&
      markOf (do (← disc).cutAround (← bolt) .z 7 24 (name := "x")) == some .exact),
  ("an axis is that of a round face", fun _ =>
    (flange.bind (·.faceAxis (.face "flange.1.wall"))).toOption.any
        (fun a => a.point.x == 7 && a.point.y == 0 && (a.dir.cross (vec 0 0 1)).isZero) &&
      (flange.bind (·.faceAxis (.face "disc.top"))).toOption.isNone),
  ("an axis is that of a round edge, or runs along a straight one, by the order of its two faces", fun _ =>
    let along := fun (s : Res Solid) (a b : String) => (s.bind (·.edgeAxis (.edge a b))).toOption
    (along flange "flange.1.wall" "disc.top").any
        (fun a => a.point.x == 7 && a.point.y == 0 && a.dir.x.isZero && a.dir.y.isZero && a.dir.z.sign > 0) &&
      (along plate "plate.front" "plate.top").any
        (fun a => a.dir.x.sign < 0 && a.dir.y.isZero && a.dir.z.isZero && a.point.y == 0 && a.point.z == 1) &&
      (along plate "plate.top" "plate.front").any (·.dir.x.sign > 0) && (along plate "plate.top" "plate.bottom").isNone),
  ("a frame at a round edge is at its centre and points out of the flat face there", fun _ =>
    let at_ := fun (a b : String) => (flange.bind (·.edgeFrame (.edge a b))).toOption
    (at_ "flange.3.wall" "disc.top").any (fun f => f.o == vec 0 7 1 && f.k == vec 0 0 1 && f.i.cross f.j == f.k) &&
      (at_ "disc.bottom" "flange.3.wall").any (fun f => f.o == vec 0 7 0 && f.k == vec 0 0 (-1) && f.over.k == vec 0 0 1) &&
      (plate.bind (·.edgeFrame (.edge "plate.front" "plate.top"))).toOption.isNone),
  ("a mirror at a flat face that is picked, at the end of the arm and where it stands", fun _ =>
    let at_ := fun (pick : FacePick) => (reportOf (do
      let s ← feature (do
        return (← feature (do return block (vec 0 0 0) (vec 6 4 1)) "foot") \ block (vec 2 1 (-1)) (vec 3 3 2)) "slot"
      s.mirrored (← s.faceFrame pick) (name := "x"))).toOption.map fun r => toString r.volume
    -- Twice 24 less 2.
    at_ (.face "foot.right") == some "44" && at_ (.face "foot.bottom") == some "44"),
  ("a pattern of nothing, in no direction, at no distance, along one line twice or onto itself is refused", fun _ =>
    let cut := fun (p : Pattern) (without : List String) => of (do (← plate).cutCopies (← drill) p without (name := "x"))
    refusedBy (cut (.along (vec 1 0 0) 3 0) []) "x" "count" && refusedBy (cut (.along (vec 0 0 0) 3 2) []) "x" "no direction" &&
      refusedBy (cut (.along (vec 1 0 0) 0 2) []) "x" "distance 0" &&
      refusedBy (cut (.along (vec 1 0 0) 3 2 (vec 2 0 0) 3 2) []) "x" "along one line" &&
      refusedBy (cut (.around .z 0) []) "x" "count" && refusedBy (cut (.around .z 5 90) []) "x" "where the first is" &&
      refusedBy (cut (.around ⟨vec 0 0 0, vec 0 0 0⟩ 5) []) "x" "no direction" &&
      refusedBy (cut (.mirror ⟨vec 0 0 0, vec 1 0 0, vec 0 1 0, vec 0 0 0⟩) []) "x" "no normal" &&
      refusedBy (cut (.along (vec 1 0 0) 3 2) ["3"]) "x" "no copy 3" &&
      refusedBy (cut (.along (vec 1 0 0) 3 2) ["1", "2"]) "x" "every copy"),
  ("copies as bodies", fun _ => bodies row == some [("row.1", "8", .exact), ("row.2", "8", .exact), ("row.3", "8", .exact)]),
  ("bodies that touch pass, and those that overlap are refused", fun _ =>
    (bodies touching).any (·.length == 3) && refusedBy close "close" "the bodies close.1 and close.2 overlap" &&
      refusedBy rings "rings" "the bodies rings.1 and rings.2 overlap" &&
      (bodies links).any (·.map (·.2.1) == ["10·π^2", "10·π^2"]) &&
      (bodies tiled).any fun l => l.length == 8 && l.all fun (_, v, m) => v == "1/2·π" && m == .exact),
  ("a pattern and a mirror of single bodies leave the others", fun _ =>
    bodies raised == some [("twins.1", "8", .exact), ("twins.2", "8", .exact), ("twins.2.raised.2", "8", .exact)] &&
      bodies turned == some [("twins.1", "8", .exact), ("twins.2", "8", .exact)] &&
      refusedBy (feature (do (← twins).mirrored xz (only := ["cube"]) (name := "x")) "x") "x" "no body cube"),
  ("bodies at a rounded angle are marked, and refused where they touch", fun _ =>
    refusedBy wedges "wedges" "do not tell apart" &&
      (bodies ringed).any fun l => l.length == 7 && l.head?.any (·.2.2 == .exact) && l.tail.all (·.2.2 == .rounded))]

/-- Two aslant cones, each the mirror image of the other, that cross. -/
def cones : Res Solid := feature do (frustum (vec 0 0 0) (vec 4 0 3) 2 1).mirrored yz

/-- What is wrong with the wheel and the cones. The volume of the cones is only looked at in its bounds. The wheel's
six spokes do not meet, so six times what one adds to the rim is what they all add. -/
def wheelFaults : List String :=
  match reportOf wheel, reportOf rim, reportOf (feature (do (← rim).joinAround (← spoke) .z 1) "wheel") with
  | .ok w, .ok r, .ok one =>
    (if (w.volume - r.volume - Val.ofSurd 6 * (one.volume - r.volume)).sign? == some 0 then [] else ["the wheel is not six spokes"]) ++
      faults "a wheel of six spokes" wheel w.volume ++
      match reportOf cones with
      | .ok r => faults "two cones that cross" cones r.volume
      | .error e => [s!"two cones that cross: {e}"]
  | _, _, _ => ["the wheel is refused"]

/-- Runs the tests and says how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  let tasks := (checks.map fun (n, ok) => Task.spawn fun _ => if ok () then [] else [n]) ++
    ((parts ++ odd).map fun (n, s, v) => Task.spawn fun _ => faults n s v) ++ [Task.spawn fun _ => wheelFaults]
  for t in tasks do
    for fault in t.get do
      failed := failed + 1
      say s!"FAILED {fault}"
  say s!"{checks.length} checks of copies, and {(parts ++ odd).length + 2} parts with copies"
  return failed

end CopyTests
