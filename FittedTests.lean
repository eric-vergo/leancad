import LeanKernel
import Tests.Loft
import Tests.LoftBuilt

/-!
# Tests of what the STEP file of a freeform body says of itself

The file of a loft, a bent pipe or an ellipsoid says that its edges fit, and that its surfaces are not compared
(`Reread.fits`). We test that it does so where that is right, and that no file does which was changed so that an edge
leaves a surface beside it, or runs between other faces.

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

/-- A bent reducer's edges are at the sides of its surface, so that one may move a point in the middle of the surface, and they still fit. -/
def bulged : Except String String := do
  let n ← (reducer 12 7).net
  let middle := fun (t : String) => match (linesOf "B_SPLINE_SURFACE_WITH_KNOTS" t).head? with
    | some l =>
      -- The control points come in rows.
      let rows := (((l.splitOn ".UNSPECIFIED.").headD "").splitOn "),(").length
      let wide := (refsIn l).length / rows
      poleMoved "B_SPLINE_SURFACE_WITH_KNOTS" (rows / 2 * wide + wide / 2) 1 t
    | none => t
  let own ← ((Step.entities "fitted" n.body).map (·.1)).mapError (·.why)
  if middle own == own then throw "nothing is changed"
  return said n middle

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
  return failed

end FittedTests
