import LeanKernel.Cutting
import LeanKernel.Parting

/-!
# Tests of splits by profiles and planes

In this file we collect the tests of bodies split by what is drawn: a profile that is revolved or extruded, open or closed, and a plane.

A cube is split six times by one profile, about each axis on both sides, with profiles of several kinds, two of them in several sizes. The 27 pieces
have to have a volume each, and all of them together that of the cube.

## Tags

split, profile, cube, volume, test
-/

open LeanKernel Solid

namespace CuttingTests

def q (a : Int) (b : Nat := 1) : Surd := .ofRat (mkRat a b)

def of (f : String) (s : Solid) : Res Solid := feature (return s) f
def cubeOf (side : Surd) : Res Solid := of "cube" (block (vec (-side / 2) (-side / 2) (-side / 2)) (vec (side / 2) (side / 2) (side / 2)))
def can : Res Solid := of "can" (cylinder (vec 0 0 0) (vec 0 0 10) 5)
def plate : Res Solid := of "plate" (block (vec 0 0 0) (vec 20 10 2))

/-- The bodies of the feature `cut`, which splits `s` by `t`. -/
def split (s : Res Solid) (t : Cutter) : Res Bodies := feature (do (← s).split t "cut") "cut"

/-- The names of the bodies of `b`, with their volumes. -/
def volumes (b : Res Bodies) : Option (List (String × String)) := do
  (← b.toOption).list.mapM fun x => do return (x.name, toString (← x.measures.get.toOption).volume)

/-- The names of the bodies of `b`, each with the mark of its recipe. -/
def marks (b : Res Bodies) : Option (List (String × Exactness)) :=
  b.toOption.map fun b => b.list.map fun (x : Body) => (x.name, x.solid.exactness)

/-- Two tori that cross, and a peg, split by a plane that goes through the peg, and touches one torus. No box tells that it only
touches, so the boundary decides, which is approximate. -/
def touched : Res Bodies := feature (do
  let tori := ring (vec 0 0 0) (vec 0 0 1) 3 1 ∪ ring (vec 5 0 (q (-1) 2)) (vec 0 0 1) 3 1
  (← (tori.bodies "tori").beside "peg" (.solid (block (vec 20 0 0) (vec 22 2 2)))).split (.plane (vec 0 0 1) (vec 0 0 1)) [] "cut") "cut"

/-- A plate without a corner, a block far away and a low block, split by a tool of numbers as exact as `m`, which fills the corner, and
goes through the low block alone. -/
def beside (m : Exactness) : Res Bodies := feature (do
  let angled := block (vec 0 0 0) (vec 20 10 4) \ block (vec 10 5 (-1)) (vec 21 11 5)
  let b ← (← (angled.bodies "angled").beside "far" (.solid (block (vec 90 0 0) (vec 91 1 1)))).beside "low" (.solid (block (vec 0 0 (-3)) (vec 1 1 (-1))))
  b.split ((block (vec 10 5 0) (vec 20 10 4) ∪ block (vec 0 0 (-3)) (vec 1 1 (-2))).withMark m) [] "cut") "cut"

/-- The angle 72.1°, whose cosine and sine are rounded, and its mark. -/
def angle : Surd × Surd := degrees (721 / 10)
def angleMark : Exactness := degreesExactness (721 / 10)

/-- A slope at that angle to the axis, in `(ρ, h)`, from `(3, 5)` on. -/
def leaning : Cutter := .revolved (0, 5) [.to (3, 5), .to (3 + 10 * angle.2, 5 - 10 * angle.1)]

/-- The cube of side 20 split by `t`, a cutter of numbers as exact as `m`. -/
def leant (t : Cutter) (m : Exactness) : Res Bodies := split (cubeOf 20) (t.withMark m)

/-- Whether `b` has `n` bodies and all have the mark `m`, in their recipes and in the boundaries of these. -/
def allMarked (b : Res Bodies) (n : Nat) (m : Exactness) : Bool := b.toOption.any fun b => b.list.length = n && b.list.all fun (x : Body) =>
  x.solid.exactness == m && x.boundary.get.toOption.any (·.exactness == m)

/-- A block without a round hole, split by a cone. In the plane of the top the cone touches the edge of the block at one point, on a
crossing that has its other end at the hole, where no root gives it. -/
def tipped : Res Bodies :=
  split (of "block" (block (vec (-5) 0 (-2)) (vec 2 8 1) \ cylinder (vec (-2) 4 (-3)) (vec (-2) 4 2) (q 7 4)))
    (.revolved (q 9 2, 1) [.to (q 11 2, -1)] (vec 1 1 (-1)) (vec (-1) 0 0))

/-- Whether `b` is refused by the feature `cut` with a sentence that has `words` in it. -/
def refusedAs (b : Res Bodies) (words : String) : Bool := match b with
  | .error e => e.feature == some "cut" && (e.why.splitOn words).length > 1
  | .ok _ => false

/-! ### The cube -/

/-- The cube of the side `side`, split by the profile about the six directions of the axes. -/
def pieces (side : Surd) (start : P2) (legs : List Leg) : Res Bodies := do
  let turns := [("right", vec 1 0 0), ("left", vec (-1) 0 0), ("back", vec 0 1 0), ("front", vec 0 (-1) 0), ("top", vec 0 0 1),
    ("bottom", vec 0 0 (-1))]
  turns.foldlM (init := (⟨[.of "" (← cubeOf side)]⟩ : Bodies)) fun b (f, a) => b.split (.revolved start legs (a := a)) [] f

/-- The profiles: straight sides, an arc about the middle of the cube, one about another point of the axis, and flat. -/
def profiles : List (String × P2 × List Leg) := [
  ("flat", (0, 9), [.to (1, 9)]),
  ("straight", (0, 10), [.to (8, 10), .to (12, 8), .to (30, 8)]),
  -- The corner at (10, 10) is as far from the axis as it is high, so that rims of different cuts touch there.
  ("straight, with cuts that touch", (0, 10), [.to (10, 10), .to (14, 8), .to (30, 8)]),
  ("an arc about the middle", (0, 12), [.arc (0, 0) false (root 80, 8), .to (30, 8)]),
  ("an arc about a point of the axis", (0, 10), [.arc (0, -15) false (15, 5), .to (30, 5)])]

/-- Profiles for a cube of side 57 whose pieces hold each other: a cone from the point (0, 2) of the axis, a ball about the middle, a cone with
its tip there, a larger ball, and flat. All numbers are fractions, and the triangles 44, 117, 125 and so on have whole sides. -/
def holding : List (String × List Leg) := [
  ("feet and a middle core", [.to (q 21 5, q 72 5), .arc (0, 0) false (q 351 25, q 132 25), .to (q 22581 1250, q 4246 625),
    .arc (0, 0) true (q 84 5, q 19 2), .to (90, q 19 2)]),
  ("deep feet", [.to (q 98 25, q 336 25), .arc (0, 0) false (q 490 37, q 168 37), .to (q 1351 74, q 1158 185),
    .arc (0, 0) true (q 84 5, q 19 2), .to (90, q 19 2)]),
  ("a large core", [.to (q 126 25, q 432 25), .arc (0, 0) false (q 2106 125, q 792 125), .to (q 4199 200, q 3553 450),
    .arc (0, 0) true (q 1463 72, q 19 2), .to (90, q 19 2)]),
  ("stairs", [.to (q 1071 65, q 272 65), .arc (0, 0) true (q 1989 125, q 748 125), .to (q 4199 200, q 3553 450),
    .arc (0, 0) true (q 1463 72, q 19 2), .to (90, q 19 2)])]

/-- The boxes and cells tell how every body lies to every one of the six tools, so that no boundary is built, and there are 27 bodies. -/
def cellsTell (side : Surd) (start : P2) (legs : List Leg) : Bool := (do
  let tools ← [vec 1 0 0, vec (-1) 0 0, vec 0 1 0, vec 0 (-1) 0, vec 0 0 1, vec 0 0 (-1)].mapM fun a =>
    ((Cutter.revolved start legs (a := a)).solidFor (some ⟨(-30, -30, -30), (30, 30, 30)⟩)).toOption
  let bodies ← tools.foldlM (init := [← (cubeOf side).toOption]) fun l t =>
    (l.map fun s => Task.spawn fun _ => (s, s.extent.bind (s.seenBy t))).foldlM (init := []) fun l x => match x.get with
      | (s, some .through) => some (l ++ [s ∩ t, s \ t])
      | (s, some _) => some (l ++ [s])
      | (_, none) => none
  return bodies.length == 27 : Option Bool) == some true

/-- What is wrong with the pieces of a cube, if anything: they are 27 with different short names, and lie as the names say, and
their volumes make up that of the cube. A corner, an edge, a centre and the core are measured, and count for all pieces of
their kind, or `all` are. -/
def wrong (side : Surd) (start : P2) (legs : List Leg) (all : Bool) : Option String :=
  match pieces side start legs with
  | .error e => some s!"refused: {e}"
  | .ok b =>
    let labels := b.list.map (·.label)
    let corner := side * q 49 100
    let named := fun (l : String) => b.list.find? (·.label == l)
    let at_ := fun (l : String) (p : P3) => (named l).any fun x => x.solid.holds p
    let kinds : List (String × Int) := [("right.back.top", 8), ("back.top", 12), ("right", 6), ("rest", 1)]
    let measured := if all then b.list.map (·, (1 : Int)) else kinds.filterMap fun (l, n) => (named l).map (·, n)
    let volumes := measured.map fun (x, n) => (x, Task.spawn fun _ =>
      x.measures.get.map fun (r : Report) => ((r.volume * Val.ofSurd (.ofRat n)).enclose, r.exactness == Exactness.exact))
    if labels.eraseDups.length ≠ 27 then some s!"the pieces are {labels}"
    else if !(at_ "right.back.top" (vec corner corner corner) && at_ "left.front.bottom" (vec (-corner) (-corner) (-corner)) &&
      at_ "right" (vec corner 0 0) && at_ "back.top" (vec 0 corner corner) && at_ "rest" (vec 0 0 0)) then some "a piece is not where its name says"
    else match volumes.mapM fun (x, v) => v.get.mapError fun (e : Refusal) => e.reworded (s!"{x.label}: {·}") with
      | .error e => some s!"{e}"
      | .ok l =>
        let sum := l.foldl (fun a (v, _) => a + v) (Iv.ofSurd 0)
        -- Bounds of an approximate volume do not count that corners were rounded.
        let off := if l.all (·.2) then 0 else mkRat 1 1000000
        let whole := Iv.ofSurd (side * side * side)
        if l.any (·.1.lo ≤ 0) then some "a piece of no volume"
        else if sum.lo ≤ whole.hi + off && whole.lo ≤ sum.hi + off && sum.hi - sum.lo ≤ mkRat 1 1000000 then none
        else some "the volumes do not make up the cube"

/-! ### Other parts -/

/-- A profile across the plate that waves, from its left end to its right one. -/
def wave : P2 × List Leg := ((0, 5), [.arc (3, 1) false (6, 5), .arc (9, 9) true (12, 5), .arc (15, 1) false (18, 5), .to (20, 5)])
def dome : P2 := (0, 7)

/-- How the solid `s` is shown to lie to `t`, with no boundary. -/
def lies (s t : Solid) : Option Seen := s.extent.bind (s.seenBy t)
def brick : Solid := block (vec 0 0 0) (vec 4 4 4)

def checks : List (String × (Unit → Bool)) := [
  ("cells tell a tool that goes through, one that misses and one that holds the part", fun _ =>
    lies brick (cylinder (vec 2 2 (-1)) (vec 2 2 5) 1) == some .through && lies brick (ball (vec 9 2 2) 4) == some .clear &&
      lies brick (ball (vec 2 2 2) 4) == some .within && lies brick (ball (vec 4 4 4) (q 1 1000)) == some .through),
  ("and one that touches in a plane, however that is written", fun _ =>
    lies brick (block (vec 4 0 0) (vec 6 4 4)) == some .clear && lies brick (block (vec 0 0 0) (vec 4 4 9)) == some .within &&
      lies brick (cylinder (vec 2 2 4) (vec 2 2 11) 1) == some .clear && lies brick brick == some .within),
  ("a tool in two parts with a common face holds a part across it", fun _ =>
    lies brick (block (vec (-1) (-1) (-1)) (vec 1 5 5) ∪ block (vec 1 (-1) (-1)) (vec 5 5 5)) == some .within),
  ("cells do not tell a ball that touches in a point, and never take it for one that goes through", fun _ =>
    lies brick (ball (vec 6 2 2) 2) == none && lies (ball (vec 2 2 2) 2) brick == none),
  ("an arc that ends along an axis is carried on straight, and that still may not cut a body", fun _ =>
    let big : Res Solid := .ok (block (vec (-10) (-10) (-10)) (vec 10 10 10))
    -- What is carried on is a cylinder, two planes, and a disc.
    refusedAs (split big (.revolved (0, -5) [.arc (0, 0) true (5, 0)])) "ends inside the body, on an arc, at (5, 0)" &&
      refusedAs (split big (.extruded (3, 0) [.arc (0, 0) true (0, 3)])) "ends inside the body, on an arc" &&
      refusedAs (split (.ok (block (vec (-2) (-2) 0) (vec 2 2 5))) (.revolved (9, 0) [.arc (6, 0) true (6, 3)])) "on an arc, at (6, 3)"),
  ("cells alone tell the bodies of a cube with pieces that hold each other", fun _ =>
    holding.all fun (_, legs) => cellsTell 57 (0, 2) legs),
  ("a cylinder split by a dome", fun _ =>
    volumes (split can (.revolved dome [.arc (0, 0) false (7, 0)])) ==
      some [("cut.inside", "(64/3 + 32·√6)·π"), ("cut.outside", "(686/3 - 32·√6)·π")]),
  ("the continuation of an arc may not cut a body, and the refusal says where it starts", fun _ =>
    let b := split can (.revolved dome [.arc (0, 0) false (q 21 5, q 28 5)])
    refusedAs b "ends inside the body, on an arc, at (21/5, 28/5)" &&
      (match b with | .error e => e.operands == [.point (vec (q 21 5) 0 (q 28 5))] | .ok _ => false)),
  ("a straight side may end inside a body, at either end", fun _ =>
    volumes (split can (.revolved (0, 7) [.to (3, 6)])) == some [("cut.inside", "925/9·π"), ("cut.outside", "1325/9·π")] &&
      volumes (split can (.revolved (0, 7) [.to (3, 6)])) == volumes (split can (.revolved (1, q 20 3) [.to (3, 6)]))),
  ("an upright line has the axis in its inside, and one drawn downwards has it outside", fun _ =>
    volumes (split can (.revolved (2, 3) [.to (2, 6)])) == some [("cut.inside", "40·π"), ("cut.outside", "210·π")] &&
      volumes (split can (.revolved (2, 6) [.to (2, 3)])) == some [("cut.inside", "210·π"), ("cut.outside", "40·π")]),
  ("a closed profile has its inside within, whichever way it is drawn", fun _ =>
    let l : List P2 := [(4, 4), (6, 4), (6, 6), (4, 6), (4, 4)]
    let made := fun (l : List P2) => volumes (split can (.revolved (l.headD (0, 0)) (l.tail.map .to)))
    made l == some [("cut.inside", "18·π"), ("cut.outside", "232·π")] && made l == made l.reverse),
  ("a plate split by a wave that ends at its sides, both ways", fun _ =>
    let there := split plate (.extruded wave.1 wave.2)
    let (start, legs) := Leg.reversed wave.1 wave.2
    volumes there == some [("cut.inside", "224 - 25·acos(7/25)"), ("cut.outside", "176 + 25·acos(7/25)")] &&
      volumes (split plate (.extruded start legs)) == some [("cut.inside", "176 + 25·acos(7/25)"), ("cut.outside", "224 - 25·acos(7/25)")]),
  ("bodies in loose pieces say so", fun _ =>
    (split plate (.extruded (0, -2) [.to (4, 12), .to (8, -2), .to (12, 12), .to (16, -2), .to (30, -3)])).toOption.map (·.loose) ==
      some ["cut.inside is in 3 loose pieces", "cut.outside is in 2 loose pieces"]),
  ("a plane, also aslant and in a sketch plane that stands", fun _ =>
    volumes (split plate (.plane (vec 5 0 0) (vec 1 0 0))) == some [("cut.inside", "300"), ("cut.outside", "100")] &&
      volumes (split plate (.plane (vec 5 0 0) (vec 1 1 1))) == some [("cut.inside", "1151/3"), ("cut.outside", "49/3")] &&
      volumes (split plate (.extruded (0, 1) [.to (4, 1)] (vec 0 0 0) (vec 1 0 0) (vec 0 0 1))) == some [("cut.inside", "200"), ("cut.outside", "200")]),
  ("about an aslant axis the two sides make up the part", fun _ =>
    (split (cubeOf 6) (.revolved (0, 1) [.to (2, 1), .to (3, 0)] (vec 1 0 0) (vec 1 1 1))).toOption.any fun (b : Bodies) =>
      (b.list.mapM fun (x : Body) => (x.measures.get.toOption).map (·.volume)).any fun l => l.length = 2 && toString (Val.sum l) == "216"),
  ("a tool that touches from outside splits nothing", fun _ =>
    [Cutter.plane (vec 0 0 27) (vec 0 0 1), .revolved (3, 0) [.to (3, 1)] (vec 30 0 0), ↑(ball (vec 0 0 32) 5),
      .revolved (0, 27) [.arc (0, 57) true (30, 57)], .plane (vec 0 0 40) (vec 0 0 1)].all fun t => refusedAs (split (cubeOf 54) t) "goes through no body"),
  ("and one that comes in a little splits off that little", fun _ =>
    volumes (split (cubeOf 54) (.plane (vec 0 0 (27 - q 1 1000000)) (vec 0 0 1))) ==
      some [("cut.inside", "729/250000"), ("cut.outside", "39365999271/250000")]),
  ("the same split again is refused, and one that shares a face with it is not", fun _ =>
    let ring := fun (h : Surd) => Cutter.revolved (0, h) [.to (10, h), .to (14, 8), .to (40, 8)]
    let once := feature (do (← cubeOf 54).split (ring 10) "first") "first"
    refusedAs (feature (do (← once).split (ring 10) [] "cut") "cut") "goes through no body" &&
      volumes (feature (do (← once).split (ring 12) [] "cut") "cut") == some [("first.inside.cut.inside", "55404 - 1744/3·π"),
        ("first.inside.cut.outside", "872/3·π"), ("first.outside", "102060 + 872/3·π")]),
  ("a body that the tool misses goes on as it is", fun _ =>
    let b := do (← split plate (.plane (vec 5 0 0) (vec 1 0 0))).split (.plane (vec 2 0 0) (vec 1 0 0)) [] "again"
    (b.toOption.map (·.names)) == some ["cut.inside", "cut.outside.again.inside", "cut.outside.again.outside"]),
  ("a body is no more exact than the boundary that shows it to be on one side", fun _ =>
    marks touched == some [("tori", .approximate), ("peg.cut.inside", .exact), ("peg.cut.outside", .exact)] &&
      marks (feature (do (← touched).split (.plane (vec 21 0 0) (vec 1 0 0)) ["peg.cut.inside"] "again") "again") ==
        some [("tori", .approximate), ("peg.cut.inside.again.inside", .exact), ("peg.cut.inside.again.outside", .exact), ("peg.cut.outside", .exact)]),
  ("a body that a tool of rounded numbers touches is no more exact than these, and one far from it is exact", fun _ =>
    marks (beside .rounded) == some [("angled", .rounded), ("far", .exact), ("low.cut.inside", .rounded), ("low.cut.outside", .rounded)] &&
      (marks (beside .exact)).any (·.all (·.2 == .exact))),
  ("a cutter with a rounded number says so, and all halves have its mark", fun _ =>
    let way := vec angle.2 0 angle.1
    let tools : List Cutter := [leaning, .revolved (0, 5) [.to (10, 5)] (a := way), .plane (vec 0 0 1) way,
      .extruded (0, 5) [.to (3, 5), .to (3 + 10 * angle.2, 5 - 10 * angle.1)], cylinder (vec 0 0 0) (vec 0 0 30) angle.2]
    angleMark == .rounded && tools.all fun t => allMarked (leant t angleMark) 2 .rounded && allMarked (leant t .exact) 2 .exact &&
      allMarked (leant t .approximate) 2 .approximate && allMarked (leant (t.placed (vec 1 0 0) (vec 0 1 0) (vec 0 0 1) (vec 1 0 0)) angleMark) 2 .rounded),
  ("such a mark goes through splits by several tools, and to the bodies that are kept", fun _ =>
    let up := leaning.withMark angleMark
    let each := feature (do (← cubeOf 20).splitEach [("up", up), ("right", .plane (vec 0 0 (-7)) (vec 0 0 (-1)))] "cut") "cut"
    let kept := feature (do (← each).keep ["cut.up", "cut.core"]) "kept"
    let left := feature (do (← each).without ["cut.up"]) "left"
    marks each == some [("cut.up", .rounded), ("cut.right", .rounded), ("cut.core", .rounded)] &&
      marks kept == some [("cut.up", .rounded), ("cut.core", .rounded)] && marks left == some [("cut.right", .rounded), ("cut.core", .rounded)] &&
      marks (feature (do (← kept).split (.plane (vec 0 0 0) (vec 1 0 0)) [] "again") "again") ==
        some [("cut.up.again.inside", .rounded), ("cut.up.again.outside", .rounded), ("cut.core.again.inside", .rounded), ("cut.core.again.outside", .rounded)]),
  ("a body far from a cutter with a rounded number is exact", fun _ =>
    let round : Cutter := (cylinder (vec 0 0 0) (vec 0 0 30) 3 : Solid)
    let far := block (vec 90 0 0) (vec 91 1 1)
    let two := feature (do (← ((← cubeOf 20).bodies "cube").beside "far" (.solid far)).split (round.withMark .rounded) [] "cut") "cut"
    marks two == some [("cube.cut.inside", .rounded), ("cube.cut.outside", .rounded), ("far", .exact)]),
  ("two pieces that touch at a point of a crossing with a rough end are two", fun _ =>
    (tipped.toOption.bind fun b => (b.list.mapM fun (x : Body) => x.pieces).toOption) == some [2, 1] &&
      (tipped.toOption.bind fun b => (b.list.mapM fun (x : Body) => do return ((← x.solid.step "piece").splitOn "MANIFOLD_SOLID_BREP(").length - 1).toOption) ==
        some [2, 1]),
  ("splits that boxes decide leave a cube exact", fun _ =>
    (marks (pieces 54 (0, 9) [.to (1, 9)])).any fun l => l.length = 27 && l.all (·.2 == .exact)),
  ("profiles that cross themselves, with what is drawn or carried on", fun _ =>
    refusedAs (split plate (.extruded (0, 5) [.to (10, 5), .to (10, 8), .to (5, 8), .to (5, 2)])) "side from (5, 8) to (5, 2) meet at (5, 5)" &&
      refusedAs (split plate (.extruded (0, 5) [.to (10, 5), .to (10, 8), .to (5, 8), .to (5, 7)])) "continuation past its end (5, 7) meet at (5, 5)"),
  ("profiles that reach past the axis, or touch it on their way", fun _ =>
    refusedAs (split can (.revolved (-1, 5) [.to (9, 5)])) "past the axis" &&
      refusedAs (split can (.revolved (1, 1) [.arc (1, 3) false (1, 5)])) "past the axis" &&
      refusedAs (split can (.revolved (9, 1) [.to (0, 5), .to (9, 9)])) "touches the axis at (0, 5)" &&
      refusedAs (split can (.revolved (0, 1) [.to (0, 5), .to (9, 5)])) "touches the axis"),
  ("what is no profile, no axis and no sketch plane", fun _ =>
    refusedAs (split can (.revolved (0, 1) [])) "no pieces" && refusedAs (split can (.revolved (0, 1) [.arc (0, 0) true (5, 5)])) "off its circle" &&
      refusedAs (split can (.revolved (0, 1) [.to (9, 1)] (a := vec 0 0 0))) "no direction" &&
      refusedAs (split can (.plane (vec 0 0 0) (vec 0 0 0))) "no length" &&
      refusedAs (split plate (.extruded (0, 1) [.to (4, 1)] (vec 0 0 0) (vec 1 0 0) (vec 1 0 1))) "not square")]

/-- Runs the tests and says how many failed. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, ok) in checks do
    if !ok () then
      failed := failed + 1
      say s!"FAILED {name}"
  for ((name, start, legs), i) in profiles.zipIdx do
    -- The names and the places hold in every size, which two of the profiles show.
    for side in if i < 2 then [54, 60, q 101 2] else [54] do
      if let some why := wrong side start legs (i = 0) then
        failed := failed + 1
        say s!"FAILED a cube of side {side} in 27 pieces, {name}: {why}"
  for (name, legs) in holding do
    let b := pieces 57 (0, 2) legs
    if (b.toOption.map fun b => (b.list.map (·.label)).eraseDups.length) != some 27 then
      failed := failed + 1
      say s!"FAILED a cube of side 57 in 27 pieces, {name}{match b with | .error e => s!": {e}" | .ok b => s!": {b.list.map fun (x : Body) => x.label}"}"
  say s!"{checks.length} checks of splits, and a cube in 27 pieces with {profiles.length + holding.length} profiles"
  return failed

end CuttingTests
