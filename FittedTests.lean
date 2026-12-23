import LeanKernel
import Tests.Loft
import Tests.LoftBuilt

/-!
# Tests of what the STEP file of a freeform body says of itself

The file of a bent pipe or an ellipsoid says that its edges fit, and that its surfaces are not compared
(`Reread.fits`). We test that it does so where that is right, and that no file does which was changed so that an edge
leaves a surface beside it, or runs between other faces. The file of a loft says that it is checked against the loft
(`Reread.lofted`), and does not where anything in it was changed, or where it is the file of another loft.

## Tags

STEP, spline, loft, test
-/

open LeanKernel LeanKernel.Net

namespace FittedTests

/-- What is written of a body, with its entities changed by `alter`. -/
def filed (n : Net) (alter : String → String := id) : Res (String × Reread.Verdict) := Step.checked "fitted" n.body alter

/-- What the file of a body says of itself. -/
def said (n : Net) (alter : String → String := id) : String := match filed n alter with
  | .ok (text, _) => (((text.splitOn "FILE_DESCRIPTION(('").getD 1 "").splitOn "'").headD ""
  | .error why => s!"refused: {why.why}"

def words : String := "written, its edges fit within 1.E-7; the surfaces are not compared"

/-- The quarter of a bent pipe of the radius 50 about the y axis. -/
def quarterTurn (t : Float) : Frame :=
  let (c, s) := ((pi / 2 * t).cos, (pi / 2 * t).sin)
  ⟨⟨50 * c, 0, 50 * s⟩, ⟨c, 0, s⟩, ⟨0, -1, 0⟩, ⟨-s, 0, c⟩⟩

/-- A bent pipe that goes from one radius to another. -/
def reducer (r r' : Float) : Shape :=
  let ends := fun (t r : Float) => lid (quarterTurn t).o ((round r 4).map fun g u => (quarterTurn t).put (g u))
  let walls := (Array.range 4).map fun i => (⟨fun u v => (quarterTurn v).put ((round (r + (r' - r) * v) 4)[i]! u), .spline⟩ : Skin)
  bounded (walls ++ ends 0 r ++ ends 1 r')

def shapeOf (t : Res Loft) : Except String Shape := (t.map (·.shape)).mapError (·.why)
def builtOf (b : Loft.Built) : Except String Shape := b.shape.mapError (·.why)

def bodies : List (String × (Unit → Except String Shape)) := [
  ("an adapter", fun _ => shapeOf LoftTests.adapter),
  ("a neck", fun _ => shapeOf LoftTests.neck),
  ("an elbow", fun _ => .ok (carried #[quarterTurn] (round 10))),
  ("a bent reducer", fun _ => .ok (reducer 12 7)),
  ("an ellipsoid", fun _ => .ok (ellipsoid {} 3 5 9)),
  ("a ball, which has no edge", fun _ => .ok (Net.ball ⟨0, 0, 0⟩ 5)),
  ("a slanted rod", fun _ => .ok (Net.rod ⟨0, 0, 0⟩ ⟨3, 4, 12⟩ 2)),
  ("a drilled adapter with a flange", fun _ => builtOf (LoftBuiltTests.adapter ∪ LoftBuiltTests.rod (vec 0 0 (-5)) (vec 0 0 0) 40 \
    LoftBuiltTests.rod (vec (-60) 0 30) (vec 60 0 30) 6))]

/-- The arguments of an entity that are numbers of others. -/
def refsIn (l : String) : List String := ((l.splitOn "#").drop 2).map fun r => "#" ++ (r.takeWhile (·.isDigit)).toString

/-- The file with the line of the entity `n` changed. -/
def lineChanged (n : String) (f : String → String) (t : String) : String :=
  "\n".intercalate ((t.splitOn "\n").map fun l => if l.startsWith (n ++ "=") then f l else l)

/-- The lines that begin with the entity `kind`. -/
def linesOf (kind t : String) : List String := (t.splitOn "\n").filter fun l => ((l.splitOn "=").getD 1 "").startsWith (kind ++ "(")

/-- The control point at the place `i` of the first spline of the type `kind` is moved by `by_` along x. -/
def poleMoved (kind : String) (i : Nat) (by_ : Rat) (t : String) : String :=
  match (linesOf kind t).head?.bind fun l => (refsIn l)[i]? with
  | none => t
  | some n => match Reread.Text.read Step.first t with
    | .error _ => t
    | .ok read => match read.point (n.drop 1).toNat! with
      | none => t
      | some p =>
        let dec := fun (x : Rat) => Net.dec (Rat.float x)
        lineChanged n (fun _ => s!"{n}=CARTESIAN_POINT('',({dec (p.x + by_)},{dec p.y},{dec p.z}));") t

/-- The first two lines of the type `kind` that differ in what they say trade it. -/
def traded (kind : String) (t : String) : String :=
  let body := fun (l : String) => "=".intercalate ((l.splitOn "=").drop 1)
  match linesOf kind t with
  | a :: rest => match rest.find? fun b => body b != body a with
    | some b => "\n".intercalate ((t.splitOn "\n").map fun l =>
        if l == a then (a.splitOn "=").headD "" ++ "=" ++ body b else if l == b then (b.splitOn "=").headD "" ++ "=" ++ body a else l)
    | none => t
  | [] => t

/-- Changes to the file of the neck after which its edges do not fit. -/
def changes : List (String × (String → String)) := [
  ("a point of an edge that is a spline, by a millionth", poleMoved "B_SPLINE_CURVE_WITH_KNOTS" 3 (mkRat 1 1000000)),
  ("a point of an edge that is a spline, by one", poleMoved "B_SPLINE_CURVE_WITH_KNOTS" 3 1),
  ("a point at the rim of a surface, by a millionth", poleMoved "B_SPLINE_SURFACE_WITH_KNOTS" 0 (mkRat 1 1000000)),
  ("two edges", traded "EDGE_CURVE"),
  ("two planes", traded "PLANE"),
  ("two surfaces", traded "B_SPLINE_SURFACE_WITH_KNOTS"),
  ("two loops", traded "EDGE_LOOP")]

/-- A control point in the middle of the first surface that is a spline is moved by `by_` along x. -/
def middleMoved (by_ : Rat) (t : String) : String := match (linesOf "B_SPLINE_SURFACE_WITH_KNOTS" t).head? with
  | some l =>
    -- The control points come in rows.
    let rows := (((l.splitOn ".UNSPECIFIED.").headD "").splitOn "),(").length
    let wide := (refsIn l).length / rows
    poleMoved "B_SPLINE_SURFACE_WITH_KNOTS" (rows / 2 * wide + wide / 2) by_ t
  | none => t

/-- A bent reducer's edges are at the sides of its surface, so that one may move a point in the middle of the surface, and they still fit. -/
def bulged : Except String String := do
  let n ← (reducer 12 7).net
  let middle := middleMoved 1
  let own ← ((Step.entities "fitted" n.body).map (·.1)).mapError (·.why)
  if middle own == own then throw "nothing is changed"
  return said n middle

/-! ### Lofts -/

open LeanKernel.Loft (Outline through)
open LoftTests (straight)

/-- What the file of the loft `t` says of itself, with its entities changed by `alter`, where it is taken for that of the loft `other`. -/
def saidOf (t : Loft) (other : Loft := t) (alter : String → String := id) : String :=
  match (do let b ← t.written; (Step.checked "loft" (do let l ← b; modify ({ · with book.loft := some other }); return l) alter).mapError (·.why) :
    Except String (String × Reread.Verdict)) with
  | .ok (text, _) => (((text.splitOn "FILE_DESCRIPTION(('").getD 1 "").splitOn "'").headD ""
  | .error why => s!"refused: {why}"

/-- Whether that is that it was compared with the loft, to the accuracy that is in the file. -/
def toldChecked (told : String) : Bool := told.startsWith "checked against the loft whose numbers the kernel holds within 1.E-"

/-- A cone to a circle about its axis, of which the kernel has six pieces, and the file one face. -/
def capped : Res Loft := straight [.point 0 0 0, (Outline.circle 6 12).moved 1 2, .regular 6 9 25] .byDirection

/-- An elbow whose upper end is tilted about the direction `axis` and is moved to the side by `off`. -/
def elbow (tilt : Rat) (off : Surd := 20) (axis : Rat := 90) : Res Loft :=
  through [.circle 15 0, ((Outline.circle 15 60).tilted tilt (axis := axis)).moved off 0] (below := .square) (above := .square)

/-- A square prism that is cut off at a slope below. -/
def cutOff : Res Loft := straight [(Outline.rect 80 40 0).tilted (-60) (axis := 90), .square 40 60]

/-- A pipe between two parallel outlines that are tilted, and one that leans. -/
def pipe : Res Loft := straight [(Outline.circle 20 0).tilted 20, (Outline.circle 20 60).tilted 20]
def leaning : Res Loft := straight [.circle 3 0, (Outline.circle 3 7).moved 5 1]

def lofts : List (String × Res Loft) := [
  ("an adapter", LoftTests.adapter),
  ("a neck", LoftTests.neck),
  ("a cone", straight [.circle 3 0, .point 0 0 7]),
  ("a frustum of a cone", straight [.circle 2 0, .circle 1 3]),
  ("a frustum of a pyramid", straight [.square 4 0, .square 2 6]),
  ("a slanted cone to a circle and on to a hexagon", capped),
  ("a vase, which is turned about its axis", through [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80]),
  ("a bud, which ends in a point", through [.circle 10 0, .circle 25 25, .point 0 0 70] (below := .square)),
  ("a spindle, which has a point at both ends", through [.point 0 0 0, .circle 20 30, .square 20 60, .point 0 0 90]),
  ("a square that widens, with sides that are swept", through [.square 2 0, .square 4 1] (below := .square) (above := .square)),
  ("a duct to one side", through [.rect 60 40 0, (Outline.circle 15 50).moved 40 0, (Outline.circle 15 80).moved 60 0] (below := .square) (above := .square)),
  ("a prism whose sides lean", through [.square 4 0, .square 4 1] (below := .leaning 45) (above := .leaning 45)),
  ("a direction that is held", through [.square 40 0, .circle 15 40, (Outline.square 30 80).turned 45] (below := .square (hold := 5)) (above := .leaning (-10) (hold := 5))),
  ("a cone that begins with its point, beside the origin", straight [.point 20 5 0, (Outline.circle 3 7).moved 20 5]),
  ("a pipe that leans", leaning),
  ("an elbow, whose upper end is tilted", elbow 45),
  ("a prism that is cut off at a slope", cutOff),
  ("a pipe between tilted ends", pipe),
  ("a square to a circle, both tilted, and on to a hexagon", through [(Outline.square 40 0).tilted 8 (axis := 50), .circle 15 40, (Outline.regular 6 25 80).tilted 20 (axis := 90)]),
  ("a tent on a tilted square", straight [(Outline.square 40 0).tilted 15, .point 0 0 60])]

/-- A face that faces the other way: the last argument of the `n`th is the other one. -/
def faced (n : Nat) (t : String) : String := match (linesOf "ADVANCED_FACE" t)[n]? with
  | some l => "\n".intercalate ((t.splitOn "\n").map fun k =>
      if k != l then k else if l.endsWith ".T.);" then (l.dropEnd 5).toString ++ ".F.);" else (l.dropEnd 5).toString ++ ".T.);")
  | none => t

/-- The first line of the type `kind` with a millionth more in its first number, the one after its placement. -/
def widened (kind : String) (t : String) : String := match (linesOf kind t).head? with
  | some l => match l.splitOn "," with
    | a :: b :: c :: rest => "\n".intercalate ((t.splitOn "\n").map fun k => if k != l then k else
        let digits := (c.splitOn ")").headD ""
        match Reread.Text.read 1 s!"#1=X('',{digits});\n" with
        | .ok x => match x.of "X" 1 with
          | some [.real q] => ",".intercalate (a :: b :: (Net.dec (Rat.float (q + mkRat 1 1000000)) ++ (c.drop digits.length).toString) :: rest)
          | _ => k
        | .error _ => k)
    | _ => t
  | none => t

/-- Changes to the files of lofts, after which they are not those of the lofts. -/
def loftChanges : List (String × Res Loft × (String → String)) :=
  (changes.map fun (name, f) => ("in a neck, " ++ name, LoftTests.neck, f)) ++ [
  ("in a neck, a surface that bulges by a millionth", LoftTests.neck, middleMoved (mkRat 1 1000000)),
  ("in a neck, a surface that bulges by one", LoftTests.neck, middleMoved 1),
  ("in a neck, a wall that faces in", LoftTests.neck, faced 0),
  ("in a cone, a wall that faces in", straight [.circle 3 0, .point 0 0 7], faced 0),
  ("in a cone, an end that faces in", straight [.circle 3 0, .point 0 0 7], faced 1),
  ("in a pyramid, a wall that faces in", straight [.square 4 0, .square 2 6], faced 0),
  ("in a pyramid, two planes", straight [.square 4 0, .square 2 6], traded "PLANE"),
  ("in a pyramid, two loops", straight [.square 4 0, .square 2 6], traded "EDGE_LOOP"),
  ("in a cone, its radius", straight [.circle 3 0, .point 0 0 7], widened "CONICAL_SURFACE"),
  ("in a cone, the circle", straight [.circle 3 0, .point 0 0 7], widened "CIRCLE"),
  ("in a vase, a point of the curve that is turned", through [.circle 20 0, .circle 30 25, .circle 12 60, .circle 18 80], poleMoved "B_SPLINE_CURVE_WITH_KNOTS" 2 (mkRat 1 1000000)),
  ("in a square that widens, a point of the curve that is swept", through [.square 2 0, .square 4 1] (below := .square) (above := .square),
    poleMoved "B_SPLINE_CURVE_WITH_KNOTS" 2 (mkRat 1 1000000)),
  ("in an elbow, a surface that bulges by a millionth", elbow 45, middleMoved (mkRat 1 1000000)),
  ("in an elbow, a wall that faces in", elbow 45, faced 0),
  ("in an elbow, two planes", elbow 45, traded "PLANE"),
  ("in a prism that is cut off, a wall that faces in", cutOff, faced 0),
  ("in a prism that is cut off, two planes", cutOff, traded "PLANE"),
  ("in a pipe between tilted ends, a wall that faces in", pipe, faced 0),
  ("in a pipe that leans, a wall that faces in", leaning, faced 0),
  ("in a tent, a point of a curve that is swept", straight [(Outline.square 40 0).tilted 15, .point 0 0 60], poleMoved "B_SPLINE_CURVE_WITH_KNOTS" 1 (mkRat 1 1000000)),
  ("in a tent, a wall that faces in", straight [(Outline.square 40 0).tilted 15, .point 0 0 60], faced 0)]

/-- Lofts that are nearly the neck, or have its outlines and another skin. -/
def otherNecks : List (String × Res Loft) := [
  ("another radius", through [.square 40 0, .circle (15 + ratio 1 1000000) 40, .regular 6 25 80]),
  ("another height", through [.square 40 0, .circle 15 (40 + mkRat 1 100000), .regular 6 25 80]),
  ("a straight skin", straight [.square 40 0, .circle 15 40, .regular 6 25 80]),
  ("ends square to the outlines", through [.square 40 0, .circle 15 40, .regular 6 25 80] (below := .square) (above := .square)),
  ("another matching", through [.square 40 0, .circle 15 40, .regular 6 25 80] (matching := .byHand [[0, 1, 3/2, 2, 3, 7/2], [5/8, 7/8, 0, 1/8, 3/8, 1/2], [4, 5, 0, 1, 2, 3]])),
  ("an adapter", LoftTests.adapter)]

/-- Lofts that are nearly the elbow. -/
def otherElbows : List (String × Res Loft) := [
  ("another tilt", elbow (45 + mkRat 1 100000)),
  ("another place", elbow 45 (off := 20 + ratio 1 1000000)),
  ("another direction of the tilt", elbow 45 (axis := 90 + mkRat 1 100000)),
  ("no tilt", elbow 0)]

/-- Runs the tests of the files of lofts, tells of each that fails, and returns how many do. -/
def runLofts (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, t) in lofts do
    let told := match t with | .ok t => saidOf t | .error why => why.why
    if !toldChecked told then failed := failed + 1; say s!"FAILED {name}: {told}"
  for (name, t, change) in loftChanges do
    match t with
    | .error why => failed := failed + 1; say s!"FAILED {name}: {why.why}"
    | .ok t =>
      let own := match t.written.bind fun b => (Step.entities "loft" b).mapError (·.why) with | .ok (data, _) => data | .error _ => ""
      if change own == own then failed := failed + 1; say s!"FAILED {name}: nothing is changed"
      if toldChecked (saidOf t (alter := change)) then failed := failed + 1; say s!"FAILED {name}: taken for the loft"
  for (own, name, others) in [(LoftTests.neck, "a neck", otherNecks), (elbow 45, "an elbow", otherElbows)] do
    match own with
    | .error why => failed := failed + 1; say s!"FAILED {name}: {why.why}"
    | .ok own => for (other, t) in others do
        match t with
        | .error why => failed := failed + 1; say s!"FAILED {other}: {why.why}"
        | .ok t => if toldChecked (saidOf own (other := t)) then failed := failed + 1; say s!"FAILED {name} taken for a loft with {other}"
  say s!"{lofts.length + loftChanges.length + otherNecks.length + otherElbows.length} checks of what the files of lofts say"
  return failed

/-- Runs the tests, tells of each that fails, and returns how many do. -/
def run (say : String → IO Unit) : IO Nat := do
  let mut failed := 0
  for (name, s) in bodies do
    match (s ()).bind (·.net) with
    | .error why => failed := failed + 1; say s!"FAILED {name}: {why}"
    | .ok n =>
      if said n != words then failed := failed + 1; say s!"FAILED {name}: {said n}"
      -- The surfaces are left open, so that no one takes the file for a checked one.
      if (filed n).toOption.any (·.2.left.isEmpty) then failed := failed + 1; say s!"FAILED {name}: nothing is left open"
  match (shapeOf LoftTests.neck).bind (·.net) with
  | .error why => failed := failed + 1; say s!"FAILED the changes: {why}"
  | .ok n =>
    let own := ((Step.entities "fitted" n.body).toOption.map (·.1)).getD ""
    for (name, change) in changes do
      if change own == own then failed := failed + 1; say s!"FAILED {name}: nothing is changed"
      if said n change == words then failed := failed + 1; say s!"FAILED {name}: {said n change}"
  match bulged with
  | .ok s => if s != words then failed := failed + 1; say s!"FAILED a surface that bulges: {s}"
  | .error why => failed := failed + 1; say s!"FAILED a surface that bulges: {why}"
  say s!"{2 * bodies.length + changes.length + 1} checks of what the files of freeform bodies say"
  return failed + (← runLofts say)

end FittedTests
